#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0

phase=$1
shift

if [[ "$phase" == setup ]]; then
  sudo mkdir -p /mnt/oma
  sudo chown "$USER" /mnt/oma
  mkdir -p "$WORK"
  git init -q "$OMA_FC"
  git -C "$OMA_FC" fetch --depth 1 https://github.com/google-deepmind/formal-conjectures.git \
    9097e2f90e66d2f6244209cb1c07f7120d17ec53
  git -C "$OMA_FC" checkout --detach FETCH_HEAD
  curl --fail --silent --show-error --location --retry 3 \
    https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    -o "$RUNNER_TEMP/elan-init.sh"
  bash "$RUNNER_TEMP/elan-init.sh" -y --default-toolchain none --no-modify-path
  echo "$ELAN_HOME/bin" >> "$GITHUB_PATH"
  cd "$OMA_FC"
  "$ELAN_HOME/bin/lake" exe cache get
  exit
fi

conic="$GITHUB_WORKSPACE/validation/e827"
poly="$GITHUB_WORKSPACE/validation/e827-polynomial"
weights="$GITHUB_WORKSPACE/validation/e827-pair-weights"
assembly="$GITHUB_WORKSPACE/validation/e827-assembly"
data="$WORK/certificate-data"
export LEAN_PATH="$WORK:$LEAN_PATH"
cd "$WORK"
shopt -s nullglob

prepare_data() {
  mkdir -p "$data/shape-certificate-lean"
  cp "$weights/"*.py "$weights/"*.json "$weights/SixPointGapBounds.lean" "$data/"
  cp "$poly/export_refutation_chunks.py" "$data/"
  tar -xzf "$poly/certificates.tar.gz" -C "$data/shape-certificate-lean"
  tar -xzf "$assembly/shape-inputs.tar.gz" -C "$data"
}

compile() {
  local module
  for module in "$@"; do
    printf '%s %s\n' "$(date -u +%FT%TZ)" "$module"
    timeout --signal=TERM 720 lean -j 1 -M 5800 -s 262144 --root="$WORK" -o "$module.olean" "$module.lean"
  done
}

audit() {
  local module=$1
  shift
  local theorem
  {
    printf 'import %s\n' "$module"
    for theorem in "$@"; do printf '#print axioms %s\n' "$theorem"; done
  } > Audit.lean
  lean -j 1 -M 5800 -s 262144 --root="$WORK" Audit.lean | tee "$module-axioms.log"
  for theorem in "$@"; do
    grep -Fx "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$module-axioms.log"
  done
}

case "$phase" in
  base)
    prepare_data
    cp "$conic/"{HyperbolaCertificate,HyperbolaCertificateData,RectangularHyperbolaRadius,RectangularHyperbolaOrdering,RectangularHyperbolaCertificateBridge,RectangularConicNormalization,RectangularConicSelection,RectangularConicRichCase,RectangularConicUnrestricted}.lean .
    cp "$poly/"{SixPointApex,SixPointCandidates,SixPointCandidateData,SixPointCandidateExclusions,SixPointRadiusCrossing,SparseRefutation,SixPointCubicSign,SixPointCubicLink,SixPointCubicBrackets,SixPointShapeCoordinates}.lean .
    cp "$weights/"*.lean .

    python3 -B -S "$data/export_pair_weight_rows.py" "$WORK/weight-rows.json"
    printf '%s  %s\n' 69d44e092aeafd95c6092cd6fcf11177d258ac36e23dedecff48d6e7ea9ee2f8 weight-rows.json |
      sha256sum --check --strict -
    python3 -B -S "$data/export_pair_weight_proofs.py" "$WORK/weight-rows.json" "$WORK"
    python3 -B -S "$data/export_small_product_bounds.py" "$WORK"
    python3 -B -S "$data/export_coordinate_bound_proofs.py" "$WORK"
    python3 -B -S "$data/export_shape_feasibility.py" "$WORK"

    compile HyperbolaCertificate HyperbolaCertificateData RectangularHyperbolaRadius \
      RectangularHyperbolaOrdering RectangularHyperbolaCertificateBridge
    compile SixPointApex SixPointCandidates SixPointCandidateData SixPointCandidateExclusions SixPointRadiusCrossing
    compile RectangularConicNormalization RectangularConicSelection RectangularConicRichCase \
      RectangularConicUnrestricted SixPointRainbowTransfer
    compile SixPointPairWeightFacts SixPointPairSemantics SixPointWeightCertificates SixPointWeightSoundness
    while read -r module; do compile "$module"; done < weight-case-modules.txt
    compile SixPointAllWeightCases SixPointSmallProduct
    while read -r module; do compile "$module"; done < small-product-modules.txt
    compile SixPointResidualScaleBounds SparseRefutation SixPointCubicSign SixPointCubicLink \
      SixPointCubicBrackets SixPointShapeCoordinates SixPointShapeRowSigns SixPointShapeBounds SixPointCoordinateLog
    while read -r module; do compile "$module"; done < coordinate-bound-modules.txt

    tar -czf "$RUNNER_TEMP/e827-common.tar.gz" -- *.olean* *.ir* SixPointResidualPolynomialCases.lean
    ;;
  cases)
    prepare_data
    case_files=()
    for shape in "$@"; do
      python3 -B -S "$data/export_refutation_chunks.py" "$data/shape-certificate-lean/$shape.lean" \
        "$WORK/$shape.lean" --modules "$WORK"
      python3 -B -S "$data/export_shape_row_identities.py" "$WORK" --module "$shape"
      python3 -B -S "$data/export_shape_feasibility.py" "$WORK" --module "$shape"
      compile "${shape}Rows"
      for part in "${shape}"RowIdentitiesPart*.lean; do
        compile "${part%.lean}"
      done
      compile "${shape}RowIdentities" "${shape}Geometry"
      for step in "${shape}"Step*.lean; do
        sum="${step/Step/Sum}"
        compile "${sum%.lean}" "${step%.lean}"
      done
      compile "${shape}Combined"
      case_files+=("$shape"*.olean* "$shape"*.ir*)
    done
    tar -czf "$RUNNER_TEMP/e827-cases.tar.gz" -- "${case_files[@]}"
    ;;
  finish)
    cp "$assembly/"{SixPointNormalizedRainbow,ElevenOnRectangularConic}.lean .
    compile SixPointResidualPolynomialCases SixPointNormalizedRainbow ElevenOnRectangularConic
    audit ElevenOnRectangularConic RichHyperbola.rich_rectangular_conic_case_of_eleven \
      RichHyperbola.rectangular_conic_case_of_twenty_one
    ;;
  *)
    printf 'Unknown verification phase %s\n' "$phase" >&2
    exit 2
    ;;
esac
