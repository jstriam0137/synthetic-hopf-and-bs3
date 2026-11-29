"""Refactor the existing sixth reader's normalization over the universal region."""
from pathlib import Path
import re
import sys

base = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
p = Path("src/Hopf/Carriers/Refinement/Local/CarrierRefinementEvaluation6.agda")
source = (base / p).read_text()
template = (base / "src/Hopf/Carriers/Boundary/Frames/CarrierRefinementEvaluation8.agda").read_text()
source = source.replace("using (postcomposeNormalized)", "using (postcomposeNormalized; restrictComposite)")
source = source.replace("adjustedLocalComparison; lowerBase; shared)",
                        "adjustedLocalComparison; adjustedLocalOperator; lowerBase; shared; all; forget)")
start = source.index("    interpolation6 :")
end = source.index("    readerComparison6 :", start)
replacement = """    point : (m : Small.Model6) (n : Large.Model6) (U : S.Region) →
      I → RK.E.Env6 U → S.Cochain6 U X
    point m n U i e = S.cochain6 (fst (lowerComparison m n U i) e)
      (λ p r u → fst (snd (localPackage m n U p r u i)) e)

    abstract
      normalAll : (m : Small.Model6) (n : Large.Model6) →
        PathP (λ i → (x : X) → S.const6 Loc.all x ≡ point m n Loc.all i (RK.E.constEnv6 Loc.all x))
          (λ x → CochainComposition.Construction.pointwiseComposite C pr le weak rank X Loc.all
            (Small.keepEnv6 m Loc.all x) (cong (Small.readEnv6 m Loc.all) (Phi.keep6 Loc.all x)))
          (Large.keepEnv6 n Loc.all)
      normalAll m n i x k = S.cochain6 (Loc.shared m n Loc.all i x k)
        (λ p r u → snd (Loc.adjustedLocalOperator m n p r i) x k)

"""
tail = template[template.index("    interpolation8 :"):template.index("    readerComparison8 :")]
replacement += re.sub(r"\ball\b", "Loc.all", tail.replace("8", "6")).replace("(λ _ _ → tt*)","(Loc.forget U)")
(out / p).parent.mkdir(parents=True, exist_ok=True)
(out / p).write_text(source[:start] + replacement + source[end:])
