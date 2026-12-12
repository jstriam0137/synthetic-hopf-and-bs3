{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.QuotientThree where

-- A low element of order three fills the entire high kernel as soon
-- as that kernel has three labels. This forces the James obstruction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-equiv-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.FromThree using (S)
open import StemSeven.SixBound using (module C)
open import StemSeven.SixKernel using (E)
open import StemSeven.Projection using (G)
open import StemSeven.SixOdd using (module High)
open import StemSeven.StableTorsion using (module At)
open import StemSeven.StableSplit using (Period)
open import StemSeven.LocalTests using (Ternary)
open import StemSeven.BoundaryConverse using (NoThree)
open import StemSeven.ThirdClass using (Kernel; module On)
import StemSeven.TorsionTransfer as TT

private
  module U = GroupStr (snd S)
  module V = GroupStr (snd G)
  module Q = GroupStr (snd C.Q)

  module Chosen (a : fst S) (p : pos 3 ℤ[ S ]· a ≡ U.1g) (nz : ¬ a ≡ U.1g)
    (ker : Kernel) (bound : Ternary) where
    small : Bound 3 (fst (High.group 9))
    small = group-equiv-bound (invGroupEquiv (At.equivalence 9)) bound
    chart = On.Charts.high a p nz ker small

    abstract
      kill : (x : fst (High.group 9)) → isInKer C.project (fst x)
      kill x = cong (fst C.project) (sym (cong fst (secEq (fst chart) x)))
        ∙ homPresℤ· C.project (fst E a) (pos (fst (invEq (fst chart) x)))
        ∙ cong (pos (fst (invEq (fst chart) x)) ℤ[ C.Q ]·_)
          (C.kills (fst E a) T.∣ a , refl ∣₁)
        ∙ rUnitℤ· C.Q (pos (fst (invEq (fst chart) x)))

  abstract
    remove : (A B : Group₀) (f : GroupHom A B) → isSurjective f → Period A 737280 →
      ((x : fst A) → pos 9 ℤ[ A ]· x ≡ GroupStr.1g (snd A) → isInKer f x) →
      (y : fst B) → pos 3 ℤ[ B ]· y ≡ GroupStr.1g (snd B) → y ≡ GroupStr.1g (snd B)
    remove A B f onto period kill y q = T.rec (GroupStr.is-set (snd B) _ _) (λ { (x , e) →
      sym (snd (TT.inverse 3 81920 2 54613 refl) B y q)
      ∙ cong (pos 2 ℤ[ B ]·_) (cong (pos 81920 ℤ[ B ]·_) (sym e)
        ∙ sym (homPresℤ· f x (pos 81920)) ∙ kill _ (sym (multiply A x 9 81920) ∙ period x))
      ∙ rUnitℤ· B (pos 2) }) (onto y)

abstract
  no-three : Kernel → Period G 737280 → (a : fst S) → pos 3 ℤ[ S ]· a ≡ U.1g →
    ¬ a ≡ U.1g → Ternary → NoThree
  no-three ker period a p nz b = remove G C.Q C.project SQ.[]surjective period
    (λ x q → Chosen.kill a p nz ker b (x , q))
