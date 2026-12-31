{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProjectedHalfLabel where

-- Orient the halves of an involution by fixing one of them.
-- A homomorphism to a cyclic group, faithful on involutions,
-- suffices. There is no need to identify the whole source.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
open import Cubical.Relation.Nullary using (¬_; yes; no; Discrete; EquivPresDiscrete)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (Period; send)
import CyclicInvolutionMatch
open IsGroupHom

module At {G H : Group₀} (c : Comm G) (f : GroupHom G H)
  (mono : (x : fst G) → Period 2 G x → isInKer f x → x ≡ GroupStr.1g (snd G))
  (n m : ℕ) (size : 2 · m ≡ suc n)
  (e : T.∥ GroupEquiv (ℤGroup/ suc n) H ∥₁)
  (w : fst G) (period : Period 2 G w) (live : ¬ (w ≡ GroupStr.1g (snd G))) where
  private
    module A = GroupStr (snd G)
    module V = GroupTheory G
    module B = GroupStr (snd H)
    double = Torsion.scale G c 2
  Half : fst G → Type₀
  Half s = pos 2 ℤ[ G ]· s ≡ w

  private
    test : Discrete (fst H)
    test = T.rec isPropDiscrete (λ a → EquivPresDiscrete (fst a) discreteFin) e

  private
    abstract
      small : (x y : fst G) → Half x → Half y → Period 2 G (A.inv x A.· y)
      small x y p q = pres· (snd double) _ _
        ∙ cong₂ A._·_ (presinv (snd double) _ ∙ cong A.inv p) q ∙ A.·InvL _

      nonzero : ¬ isInKer f w
      nonzero t = live (mono w period t)

      identify : (a : fst G) → Period 2 G a → ¬ isInKer f a → a ≡ w
      identify a k t = V.·CancelR w (mono (a A.· w) vanish zero ∙ sym absorb)
        where
        fact : fst f a ≡ fst f w
        fact = T.rec (B.is-set _ _) (λ g → CyclicInvolutionMatch.At.unique n g m size
          (fst f a) (fst f w) (send {n = 2} f a k) (send {n = 2} f w period) t nonzero) e
        vanish : Period 2 G (a A.· w)
        vanish = pres· (snd double) _ _ ∙ cong₂ A._·_ k period ∙ A.·IdL _
        absorb : w A.· w ≡ A.1g
        absorb = cong (w A.·_) (sym (A.·IdR w)) ∙ period
        zero : isInKer f (a A.· w)
        zero = pres· (snd f) a w ∙ cong (B._· fst f w) fact
          ∙ sym (pres· (snd f) w w) ∙ cong (fst f) absorb ∙ pres1 (snd f)

  abstract
    shift : (x y : fst G) → Half x → Half y → (x ≡ y) ⊎ (x A.· w ≡ y)
    shift x y p q with test (fst f (A.inv x A.· y)) B.1g
    ... | yes t = inl (V.·CancelL (A.inv x)
      (A.·InvL _ ∙ sym (mono _ (small x y p q) t)))
    ... | no t = inr (cong (x A.·_) (sym (identify _ (small x y p q) t))
      ∙ A.·Assoc _ _ _ ∙ cong (A._· y) (A.·InvR _) ∙ A.·IdL _)

  module From (s : fst G) (p : Half s) where
    decode : Fin 2 → fst G
    decode (0 , _) = s
    decode (1 , _) = s A.· w
    decode (2 , ())
    abstract
      code : (y : fst G) → Half y → Σ[ i ∈ Fin 2 ] decode i ≡ y
      code y r with shift s y p r
      ... | inl t = fzero , t
      ... | inr t = fone , t
