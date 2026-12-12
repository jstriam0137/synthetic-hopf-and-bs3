{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.TripleImage where

-- A Hopf invariant of absolute value two on the suspension kernel
-- bounds the image of the tripled suspension by twice the corresponding
-- bound in the fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos; -_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (kernel-read)
open import StemThree.CyclicCoordinateBound using (coordinate-bound)
open import StemSeven.TripleEight using (triple)

module At (A B F S : Group₀) (comm : (x y : fst B) →
  GroupStr._·_ (snd B) x y ≡ GroupStr._·_ (snd B) y x)
  (E : GroupHom A B) (onto : isSurjective E) (H : GroupHom A ℤGroup)
  (j : GroupHom F B)
  (lift₀ : (a : fst A) → fst H a ≡ pos 0 → isInIm j (fst E a))
  (z : fst A) (signed : (fst H z ≡ pos 2) ⊎ (fst H z ≡ - pos 2))
  (zero : isInKer E z) (chart : PT.∥ GroupEquiv F S ∥₁)
  (small : ImageBound 4 (pos 3 ℤ[ S ]·_)) where
  private
    open IsGroupHom
    module P = GroupStr (snd B)
    module U = GroupStr (snd A)
    t = triple B comm
    proj = compGroupHom E t

    module With (e : GroupEquiv F S) where
      i = invGroupEquiv e
      h = compGroupHom (GroupEquiv→GroupHom i) j
      over : (a : fst A) → fst H a ≡ pos 0 →
        PT.∥ Σ[ u ∈ fst S ] fst h (pos 3 ℤ[ S ]· u) ≡ fst proj a ∥₁
      over a p = PT.map choose (lift₀ a p)
        where
        choose : (Σ[ v ∈ fst F ] fst j v ≡ fst E a) →
          Σ[ u ∈ fst S ] fst h (pos 3 ℤ[ S ]· u) ≡ fst proj a
        choose (v , q) = invEq (fst i) v , homPresℤ· h (invEq (fst i) v) (pos 3)
          ∙ cong (fst t) (cong (fst j) (secEq (fst i) v) ∙ q)

      partial : ImageBound 4 (kernel-read proj H)
      partial = image-via (kernel-read proj H) (fst h ∘ (pos 3 ℤ[ S ]·_))
        (λ { (a , p) → over a p }) (image-postcompose (pos 3 ℤ[ S ]·_) (fst h) small)

    abstract
      kernel-small : ImageBound 4 (kernel-read proj H)
      kernel-small = PT.rec (isPropImageBound 4 (kernel-read proj H)) With.partial chart
      positive : Σ[ u ∈ fst A ] (fst H u ≡ pos 2) × isInKer proj u
      positive = orient signed
        where
        kills : isInKer proj z
        kills = cong (fst t) zero ∙ pres1 (snd t)
        orient : (fst H z ≡ pos 2) ⊎ (fst H z ≡ - pos 2) →
          Σ[ u ∈ fst A ] (fst H u ≡ pos 2) × isInKer proj u
        orient (inl p) = z , p , kills
        orient (inr p) = U.inv z , (presinv (snd H) z ∙ cong -_ p) ,
          (presinv (snd proj) z ∙ cong P.inv kills ∙ GroupTheory.inv1g B)

  abstract
    bound : ImageBound 8 (pos 3 ℤ[ B ]·_)
    bound = precompose-surjection (fst t) (fst E) onto
      (coordinate-bound proj H 1 (fst positive) (fst (snd positive)) (snd (snd positive)) kernel-small)
