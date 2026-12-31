{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DyadicRestriction where

-- Restrict a homomorphism to a chosen level of the binary filtration.
-- A binary lift can be forced into the very same level if the kernel has
-- no binary torsion. This gives honest equivalences with forward formulas.

open import Cubical.Foundations.Prelude hiding (lower; lift)
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; isInjective→isMono; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import KernelLabels using (restricted)
open import BinaryBounds using (Upper; Image; module Along)
open import BinaryAscent using (Lower)
import BinaryReach
open IsGroupHom

module At {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
  (faithful : (r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x →
    x ≡ GroupStr.1g (snd G)) where
  module A (r : ℕ) = Torsion G c (2 ^ r)
  module B (r : ℕ) = Torsion H d (2 ^ r)

  map : (r : ℕ) → GroupHom (A.group r) (B.group r)
  map r = (λ x → fst f (fst x) , send {n = 2 ^ r} f _ (snd x)) ,
    makeIsGroupHom (λ x y → kerGroup≡ (B.scale r) (pres· (snd f) (fst x) (fst y)))

  abstract
    mono : (r : ℕ) → isInjective (restricted c f r)
    mono r (x , t) p = kerGroup≡ (A.scale r) (faithful r x t p)

    inject : (m : ℕ) → Image m c f → Upper {G} m c
    inject m b r l a = T.map (λ { (v , t) → v , λ i j p →
      isInjective→isMono (restricted c f r) (mono r) (t i j p) }) (b r l a)

    upper : (m : ℕ) → Upper {H} m d → Upper {G} m c
    upper m b = inject m (Along.via c d f m b)

    lower : (m : ℕ) → Lower {G} m c → Lower {H} m d
    lower m = T.map λ { (r , v , t) → r , (λ i → fst (map r) (v i)) ,
      λ {i} {j} p → t (isInjective→isMono (restricted c f r) (mono r)
        {x = v i} {y = v j} (cong fst p)) }

  module With (finite : T.∥ Σ[ b ∈ ℕ ] Killed (suc b) G ∥₁)
    (hit : (r : ℕ) (x : fst H) → Period (2 ^ r) H x → isInIm f x) where
    private
      abstract
        lift : (r : ℕ) (x : fst G) (k : ℕ) → Period (2 ^ k) G x →
          Period (2 ^ r) H (fst f x) → Period (2 ^ r) G x
        lift r x k t p = faithful k _ (send {n = 2 ^ k} (A.scale r) x t)
          (homPresℤ· f x (pos (2 ^ r)) ∙ p)

        onto : (r : ℕ) → isSurjective (map r)
        onto r (y , p) = T.map (λ { (x , s , k , t) →
          (x , lift r x k t (subst (Period (2 ^ r) H) (sym s) p)) , kerGroup≡ (B.scale r) s })
          (BinaryReach.lift c f r y p (hit r y p) finite)

    step : (r : ℕ) → GroupEquiv (A.group r) (B.group r)
    step r = BijectionIsoToGroupEquiv (bijIso (map r) (λ x t → mono r x (cong fst t)) (onto r))

    natural : (r : ℕ) (x : fst (A.group r)) →
      fst (fst (fst (step r)) x) ≡ fst f (fst x)
    natural r x = refl
