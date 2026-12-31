{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryBoundaryTest where

-- Compare a cyclic boundary of order dividing six with a
-- distinguished order-two element in its image. A comparison
-- with 2-divisible kernel suffices for every bounded detector.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import StemSeven.TorsionTransfer using (Comm; inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

C₆ = ℤGroup/ 6
private
  split : (x : fst C₆) →
    (pos 3 ℤ[ C₆ ]· x ≡ (0 , tt)) ⊎ (pos 3 ℤ[ C₆ ]· x ≡ (3 , tt))
  split (0 , _) = inl refl
  split (1 , _) = inr refl
  split (2 , _) = inl refl
  split (3 , _) = inr refl
  split (4 , _) = inl refl
  split (5 , _) = inr refl
  split (6 , ())

module At {X W : Group₀} (i : GroupHom X W)
  (halve : (x : fst X) → isInKer i x →
    T.∥ Σ[ y ∈ fst X ] isInKer i y × (pos 2 ℤ[ X ]· y ≡ x) ∥₁) where
  private
    module A = GroupStr (snd X)
    module B = GroupStr (snd W)
    abstract
      divide : (n : ℕ) (x : fst X) → isInKer i x →
        T.∥ Σ[ y ∈ fst X ] pos (2 ^ n) ℤ[ X ]· y ≡ x ∥₁
      divide zero x q = T.∣ x , A.·IdR x ∣₁
      divide (suc n) x q = T.rec T.squash₁ (λ { (v , t , p) → T.map
        (λ { (z , s) → z , multiply X z 2 (2 ^ n) ∙ cong (pos 2 ℤ[ X ]·_) s ∙ p })
        (divide n v t) }) (halve x q)

  module Read {Y : Group₀} (c : Comm Y) (f : GroupHom X Y)
    (r k : ℕ) (bound : Killed (r · (2 ^ k)) Y) where
    private
      module D = GroupStr (snd Y)
      g = compGroupHom f (Torsion.scale Y c r)
    abstract
      kernel : (x : fst X) → isInKer i x → Period r Y (fst f x)
      kernel x t = T.rec (D.is-set _ _) (λ { (v , q) →
        cong (pos r ℤ[ Y ]·_) (cong (fst f) (sym q) ∙ homPresℤ· f v (pos (2 ^ k)))
          ∙ sym (multiply Y (fst f v) r (2 ^ k)) ∙ bound _ }) (divide k x t)

      agree : (x y : fst X) → fst i x ≡ fst i y → fst g x ≡ fst g y
      agree x y q = GroupTheory.·CancelR Y (D.inv (fst g y))
        (cong (fst g x D.·_) (sym (presinv (snd g) y)) ∙ sym (pres· (snd g) x _)
          ∙ kernel (x A.· A.inv y) (pres· (snd i) x _ ∙ cong₂ B._·_ q (presinv (snd i) y)
            ∙ B.·InvR _) ∙ sym (D.·InvR _))

  module Cyclic {Z : Group₀} (e : GroupEquiv C₆ Z) (d : GroupHom Z W)
    (v : fst X) (period : Period 2 X v) (hit : isInIm d (fst i v))
    (live : ¬ isInKer i v) where
    private
      f = compGroupHom (GroupEquiv→GroupHom e) d
      a = fst f (3 , tt)
      Cases : fst W → Type₀
      Cases y = (y ≡ B.1g) ⊎ (y ≡ a)

      abstract
        choice : (z : fst Z) → Cases (pos 3 ℤ[ W ]· fst d z)
        choice z = subst Cases (homPresℤ· f u (pos 3)
          ∙ cong (pos 3 ℤ[ W ]·_) (cong (fst d) (secEq (fst e) z)))
          (Sum.map (λ p → cong (fst f) p ∙ pres1 (snd f)) (cong (fst f)) (split u))
          where
          u : fst C₆
          u = invEq (fst e) z

        match : fst i v ≡ a
        match = T.rec (B.is-set _ _) (λ { (z , p) → Sum.rec
          (λ t → Empty.rec (live (sym (equal z p) ∙ t))) (λ t → sym (equal z p) ∙ t)
          (choice z) }) hit
          where
          equal : (z : fst Z) → fst d z ≡ fst i v → pos 3 ℤ[ W ]· fst d z ≡ fst i v
          equal z p = cong (pos 3 ℤ[ W ]·_) p ∙ sym (B.·IdR _)
            ∙ snd (inverse 2 3 1 1 refl) W _ (send {n = 2} i v period)

    CasesAt : fst X → Type₀
    CasesAt x = T.∥ (isInKer i (pos 3 ℤ[ X ]· x)) ⊎ (fst i (pos 3 ℤ[ X ]· x) ≡ fst i v) ∥₁
    abstract
      cases : (x : fst X) → isInIm d (fst i x) → CasesAt x
      cases x = T.map (λ { (z , p) → let b = homPresℤ· i x (pos 3) ∙ cong (pos 3 ℤ[ W ]·_) (sym p) in
        Sum.map (λ t → b ∙ t) (λ t → b ∙ t ∙ sym match) (choice z) })

    module View {Y : Group₀} (c : Comm Y) (f : GroupHom X Y) (bound : Killed 6 Y)
      (vanish : isInKer f v) where
      private module R = Read c f 3 1 bound
      private module D = GroupStr (snd Y)
      abstract
        triple : (x : fst X) → isInIm d (fst i x) → Period 3 Y (fst f x)
        triple x h = sym (D.·IdR _) ∙ cong ((pos 3 ℤ[ Y ]· fst f x) D.·_) (sym (bound (fst f x)))
          ∙ sym (distrℤ· Y (fst f x) (pos 3) (pos 6)) ∙ multiply Y (fst f x) 3 3
          ∙ cong (pos 3 ℤ[ Y ]·_) (sym (homPresℤ· f x (pos 3)))
          ∙ T.rec (D.is-set _ _) (Sum.rec (R.kernel (pos 3 ℤ[ X ]· x))
            (λ t → R.agree (pos 3 ℤ[ X ]· x) v t ∙ cong (pos 3 ℤ[ Y ]·_) vanish ∙ rUnitℤ· Y _)) (cases x h)
