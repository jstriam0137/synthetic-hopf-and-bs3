{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthAlphaDescent where

-- The null-Hopf relation on S¹² descends through the last two
-- binary kernels at the prime three. Consequently every possible
-- left letter of ⟨x, α₁(17),3⟩ on S¹⁰ admits the first null.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import SmallTorsion using (module Powers)
open import TenthSuspensions using (A; E₁₀; E₁₁; module Ten; module Eleven; kernel-ten)
open import TenthKernels using (module K₁₀)
open import StableStems.Range using (module Stem)
open import StemSeven.Signs using (module At)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import SuspensionComposition using (iterate; raise; module Post)
open import BetaOne as B using (α₁)
import MarkedNullHopf
open IsGroupHom
open S using (∣_∣₂)

private
  module C = Chart 239 (Stem.G 7 3) (seventh-stem 3)
  pre = B.Coset.pre

  abstract
    stable : (x : fst (Stem.G 7 3)) → isInKer pre x
    stable x = let k = pos (fst (invEq (fst (seventh-stem 3)) x)) in
      cong (fst pre) (sym (C.generates x)) ∙ homPresℤ· pre C.generator k
        ∙ cong (k ℤ[ A 12 ]·_) (cong (fst pre) (seventh-stem-at-one 3)
          ∙ MarkedNullHopf.left) ∙ rUnitℤ· (A 12) k

    two : (x : fst (A 10)) → isInKer E₁₀ x → Period 2 (A 10) x
    two x p = T.rec (S.squash₂ _ _) (λ { (v , t) →
      cong (pos 2 ℤ[ A 10 ]·_) (sym t) ∙ send {n = 2} Ten.Current.attaching v (K₁₀.C.period v) })
      (transport (kernel-ten x) p)

    last : (x : fst (A 11)) → isInKer E₁₁ x → Period 2 (A 11) x
    last x p = Sum.rec (λ t → cong (pos 2 ℤ[ A 11 ]·_) t ∙ rUnitℤ· (A 11) (pos 2))
      (λ t → cong (pos 2 ℤ[ A 11 ]·_) t ∙ At.double (A 11) Eleven.square ∙ Eleven.twice)
      (Eleven.kernel x p)

    cancel : (G : Group₀) (x : fst G) → Period 3 G x → Period 2 G x → x ≡ GroupStr.1g (snd G)
    cancel G x p q = sym (GroupStr.·IdR (snd G) x) ∙ Powers.difference G x 1 2 p q

    descend : (x : fst (A 10)) → Period 3 (A 10) x →
      fst E₁₁ (fst E₁₀ x) ≡ 1π' 22 → x ≡ 1π' 20
    descend x t p = cancel (A 10) x t (two x
      (cancel (A 11) _ (send {n = 3} E₁₀ x t) (last _ p)))

abstract
  vanishes : (f : S₊∙ 17 →∙ S₊∙ 10) → ∣ f ∘∙ α₁ 12 ∣₂ ≡ 1π' 20
  vanishes f = descend _ (send {n = 3} (π'∘∙Hom 19 f) _ (B.three 12))
    (Post.natural 19 16 9 f 2 ∣ α₁ 12 ∣₂
     ∙ cong (fst (π'∘∙Hom 21 (raise 16 9 2 f))) (cong (fst (fst (Stem.step 3 13))) (B.step 12))
     ∙ stable ∣ raise 16 9 2 f ∣₂)
