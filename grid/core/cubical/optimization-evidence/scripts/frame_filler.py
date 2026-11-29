"""Map the existing frame filler before invoking Cubical's uniqueness of composition."""
from pathlib import Path
import sys

folder=Path(sys.argv[1])/"src/Hopf/Carriers/Boundary/Frames"
frame=folder/"FrameComposition.agda"
code=frame.read_text()+"""

  abstract
    mapAgreement : {ℓ' : Level} {B : Type ℓ'} (f : Frame → B)
      {a b c : Frame} (p : a ≡ b) (q : b ≡ c) →
      cong f p ∙ cong f q ≡ cong f (composite p q)
    mapAgreement {a = a} f p q = cong fst
      (compPath-unique (refl {x = f a}) (cong f p) (cong f q)
        (cong f p ∙ cong f q , compPath-filler (cong f p) (cong f q))
        (cong f (composite p q) , (λ j i → f (pointwiseFill p q j i))))
"""
code=code.replace("mapAgreement {a = a} f p q","mapAgreement f {a = a} p q")
frame.write_text(code)
high=folder/"CochainPathComposition8.agda"
code=high.read_text()
old="""    compositionAgrees a b = sym (cong-∙ unpack (cong pack a) (cong pack b)) ∙
      cong (cong unpack) (G.agrees (cong pack a) (cong pack b))"""
assert code.count(old)==1
high.write_text(code.replace(old,"""    compositionAgrees a b = G.mapAgreement unpack (cong pack a) (cong pack b)"""))
