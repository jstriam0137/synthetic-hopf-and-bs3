{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DetectDivision where

-- A map whose image contains all m-fold multiples detects
-- p-divisibility whenever m acts invertibly on p-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; Inverse)
open import StemSeven.JamesResidual using (module Cokernel)
open import RelativeMultiple using (Divisible)
import ScalarDivision

module At (G : Group₀) (c : Comm G) (p : ℕ) where
  module D = ScalarDivision.At G c p
  module C = Cokernel D.P c

  abstract
    drop : (m : ℕ) → Inverse p m → (x : fst G) → D.Has (pos m ℤ[ G ]· x) → D.Has x
    drop m (i , t) x u = C.kernel x
      (sym (t C.Q (fst C.project x) (sym (homPresℤ· C.project x (pos p))
        ∙ C.kills _ T.∣ x , refl ∣₁)) ∙ cong (pos i ℤ[ C.Q ]·_)
          (sym (homPresℤ· C.project x (pos m)) ∙ C.kills _ u) ∙ rUnitℤ· C.Q (pos i))

    along : {A : Group₀} (f : GroupHom A G) (m : ℕ) → Inverse p m →
      ((x : fst G) → isInIm f (pos m ℤ[ G ]· x)) → Divisible p A → Divisible p G
    along f m u reach div x = drop m u x (T.rec T.squash₁ (λ { (v , t) →
      subst D.Has t (D.along f div v) }) (reach x))
