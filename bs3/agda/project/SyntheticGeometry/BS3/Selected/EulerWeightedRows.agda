{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerWeightedRows where

-- Exact selected Euler rows on the full right input meridian.  The
-- reflected row carries both of the actual flip endpoint gauges.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.EulerHopfInput as I
import SyntheticGeometry.BS3.Selected.EulerPolePaths as P

read-arc : (f : I.Q → I.Q) (q : I.Q)
  → cong (λ z → I.read2 (Jn.join→ (λ b → b) f z)) (I.arc q)
    ≡ S.merid (I.read (f q))
read-arc f q = congFunct (λ z → I.read2 (Jn.join→ (λ b → b) f z))
    (Jn.push true q) (sym (Jn.push false q))
  ∙ sym (rUnit (S.merid (I.read (f q))))

private
  reflected-base : (f g : I.Q → I.Q) (q : I.Q)
    → (refl ∙ cong (λ z → I.read2 (Jn.join→ (λ b → b) f (Jn.join→ not g z))) (I.arc q)) ∙ refl
      ≡ sym (S.merid (I.read (f (g q))))
  reflected-base f g q = cong (λ p → (refl ∙ p) ∙ refl)
      (congFunct (λ z → I.read2 (Jn.join→ (λ b → b) f (Jn.join→ not g z)))
        (Jn.push true q) (sym (Jn.push false q)))
    ∙ cong (_∙ refl)
      (sym (lUnit (refl ∙ sym (S.merid (I.read (f (g q))))))
        ∙ sym (lUnit (sym (S.merid (I.read (f (g q)))))))
    ∙ sym (rUnit (sym (S.merid (I.read (f (g q))))))

reflected-arc : (raw : Bool → Bool) (e : raw ≡ not) (f g : I.Q → I.Q) (q : I.Q)
  → (sym (cong P.pole (funExt⁻ e true))
      ∙ cong (λ z → I.read2 (Jn.join→ (λ b → b) f (Jn.join→ raw g z))) (I.arc q))
      ∙ cong P.pole (funExt⁻ e false)
    ≡ sym (S.merid (I.read (f (g q))))
reflected-arc raw e f g q = J
  (λ r p → (sym (cong P.pole (funExt⁻ (sym p) true))
      ∙ cong (λ z → I.read2 (Jn.join→ (λ b → b) f (Jn.join→ r g z))) (I.arc q))
      ∙ cong P.pole (funExt⁻ (sym p) false)
    ≡ sym (S.merid (I.read (f (g q)))))
  (reflected-base f g q) (sym e)

real-edge : (a c d : C)
  → cong (I.action (Jn.inl a)) (Jn.push c d)
    ≡ S.merid (I.read (P.R.A.rotate (multiply a a) (I.longitude (I.ratio c d))))
real-edge a c d = read-arc (P.R.A.rotate (multiply a a)) (I.longitude (I.ratio c d))

imaginary-edge : (b c d : C)
  → (sym (cong P.pole (P.flip-reading true))
      ∙ cong (I.action (Jn.inr b)) (Jn.push c d))
      ∙ cong P.pole (P.flip-reading false)
    ≡ sym (S.merid (I.read (P.R.A.rotate (multiply (conjugate b) (conjugate b))
      (Jn.join→ P.R.flip (λ v → v) (I.longitude (I.ratio c d))))))
imaginary-edge b c d = reflected-arc P.R.flip (funExt P.flip-reading)
  (P.R.A.rotate (multiply (conjugate b) (conjugate b)))
  (Jn.join→ P.R.flip (λ v → v)) (I.longitude (I.ratio c d))
