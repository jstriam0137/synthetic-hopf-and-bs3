"""Factor the large stage start-normalization equation through the universal source region."""
import sys
import re
from pathlib import Path

root=Path(sys.argv[1])
grade=int(sys.argv[2]) if len(sys.argv)>2 else 8
folder={8:"Boundary/Frames",7:"LocalOperators",6:"Refinement/Local",5:"Refinement/Local",4:"Refinement/Local"}[grade]
target=root/f"src/Hopf/Carriers/{folder}/CarrierRefinementEvaluation{grade}.agda"
code=target.read_text()
marker="module Construction {ℓ : Level}"
generic="""private
  restrictComposite : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'}
    (f : A → B) {x y z : A} (p : x ≡ y) (q : y ≡ z)
    {r : x ≡ z} → p ∙ q ≡ r → cong f p ∙ cong f q ≡ cong f r
  restrictComposite f p q e = sym (cong-∙ f p q) ∙ cong (cong f) e

"""
assert code.count(marker)==1
code=code.replace(marker,generic+marker)
start=code.index(f"    startNormal{grade} m n U i x =")
end=code.index("\n\n",start)
new=f"""    startNormal{grade} m n U i x = restrictComposite
      (S.res{grade} {{U = U}} {{V = all}} (λ _ _ → tt*) {{X = X}})
      (Small.keepEnv{grade} m all x)
      (cong (Small.readEnv{grade} m all) (Phi.keep{grade} all x))
      (CochainComposition.Construction.compositionAgrees C pr le weak rank X all
        (Small.keepEnv{grade} m all x) (cong (Small.readEnv{grade} m all) (Phi.keep{grade} all x))) i"""
code=code[:start]+new+code[end:]
if grade<7:
    # At these ranks the complete local model already exports its universal region.
    code=code.replace("lowerBase; shared)","lowerBase; shared; all; forget)")
    body=code[code.index(f"    startNormal{grade} m n U i x ="):]
    first,rest=body.split("\n\n",1)
    first=re.sub(r"\ball\b","Loc.all",first).replace("(λ _ _ → tt*)","(Loc.forget U)")
    code=code[:code.index(f"    startNormal{grade} m n U i x =")]+first+"\n\n"+rest
target.write_text(code)
