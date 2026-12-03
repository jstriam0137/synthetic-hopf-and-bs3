{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveMilnorWeightedPaths where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; discreteℕ; injSuc)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
open import Cubical.Data.Bool using (true; false)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HopfInvariantOne.Algebra.ProjectiveChronologicalPaths as Path
import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep as Mask
import HopfInvariantOne.Algebra.ProjectiveMilnorForwardHistories as Forward

list : ∀ {n} {S : Type₀} → V.Vec S n → L.List S
list V.[] = L.[]
list (s V.∷ w) = s L.∷ list w

module At (R : CommRing ℓ-zero) (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (S : Type₀) (weight : S → R .fst) where
  module F = Forward.At R two-zero S weight using (mark; masks; forward; diagonal-input)
  open CommRingStr (R .snd)
  module Ring = RingTheory (CommRing→Ring R)
  module E = Exponentiation R
  G = CommRing→AbGroup R
  module P = Path.Fold G using (masks; paths; terminal)

  factors : ∀ {p} → V.Vec S p → V.Vec ℕ p → R .fst
  factors V.[] V.[] = 1r
  factors (s V.∷ w) (k V.∷ ds) = weight s E.^ k · factors w ds
  private
    scale : ∀ a → AbGroupHom G G
    scale a .fst v = a · v
    scale a .snd = makeIsGroupHom (·DistR+ a)
    mark-same : ∀ s → F.mark s s ≡ 1r
    mark-same zero = refl
    mark-same (suc s) = mark-same s
    mark-other : ∀ s k → ¬ (s ≡ k) → F.mark s k ≡ 0r
    mark-other zero zero ne = Empty.rec (ne refl)
    mark-other zero (suc k) ne = refl
    mark-other (suc s) zero ne = refl
    mark-other (suc s) (suc k) ne = mark-other s k (λ e → ne (cong suc e))
    diagonal-same : ∀ {r} (xs : Mask.Heights r) → F.diagonal-input F.mark xs xs ≡ 1r
    diagonal-same V.[] = refl
    diagonal-same (s V.∷ xs) = cong₂ _·_ (mark-same s) (diagonal-same xs) ∙ ·IdL _
    diagonal-other : ∀ {r} (xs hs : Mask.Heights r) → ¬ (xs ≡ hs) → F.diagonal-input F.mark xs hs ≡ 0r
    diagonal-other V.[] V.[] ne = Empty.rec (ne refl)
    diagonal-other (s V.∷ xs) (h V.∷ hs) ne with discreteℕ s h
    ... | no diff = cong (_· F.diagonal-input F.mark xs hs) (mark-other s h diff) ∙ Ring.0LeftAnnihilates _
    ... | yes eq = cong (F.mark s h ·_) (diagonal-other xs hs (λ e → ne (cong₂ V._∷_ eq e))) ∙ Ring.0RightAnnihilates _
    masks : ∀ n f → P.masks n f ≡ F.masks n f
    masks zero f = refl
    masks (suc n) f = cong₂ _+_ (masks n (λ cs → f (true V.∷ cs))) (masks n (λ cs → f (false V.∷ cs)))
  weighted : ∀ {r p} (w : V.Vec S p) (xs hs : Mask.Heights r) →
    P.paths p xs hs (factors w) ≡ F.forward (list w) xs hs
  weighted {r} V.[] xs hs with V.VecPath.discreteA→discreteVecA discreteℕ r xs hs
  ... | yes eq = sym (cong (F.diagonal-input F.mark xs) (sym eq) ∙ diagonal-same xs)
  ... | no ne = sym (diagonal-other xs hs ne)
  weighted {r} (s V.∷ w) xs hs = masks r _ ∙ cong (F.masks r) (funExt λ cs →
    sym (Path.Map.natural (scale (weight s E.^ Mask.cost xs cs)) _ (Mask.apply xs cs) hs (factors w))
    ∙ cong (weight s E.^ Mask.cost xs cs ·_) (weighted w (Mask.apply xs cs) hs))
