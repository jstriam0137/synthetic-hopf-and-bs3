{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SymmetryCoherence where

-- Naturality of the retained inverse-distribution filler under an
-- actual equivalence.  Ordinary equivalence induction reduces to its
-- identity law; that law is proved in the contractible space of the
-- complete composite edge and square.  No fixed path type is truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as F

private variable ℓ ℓ′ : Level

Statement : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y)
  {x y z : X} → x ≡ y → y ≡ z → Type ℓ′
Statement f p q =
  cong (cong f) (symDistr p q) ∙ congFunct f (sym q) (sym p)
  ≡ cong sym (congFunct f p q) ∙ symDistr (cong f p) (cong f q)

private
  identity : {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → congFunct (λ x → x) p q ≡ refl
  identity p q = cong (cong fst)
    (isContr→isProp (isContr→isContrPath (F.contractible p q) _ _)
      (F.functor (λ x → x) p q) refl)

  at-identity : {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → Statement (λ x → x) p q
  at-identity p q = cong (symDistr p q ∙_) (identity (sym q) (sym p))
    ∙ sym (rUnit (symDistr p q)) ∙ lUnit (symDistr p q)
    ∙ cong (_∙ symDistr p q) (sym (cong (cong sym) (identity p q)))

natural : {X Y : Type ℓ} (e : X ≃ Y)
  {x y z : X} (p : x ≡ y) (q : y ≡ z) → Statement (e .fst) p q
natural {Y = Y} = EquivJ
  (λ X e → {x y z : X} (p : x ≡ y) (q : y ≡ z) → Statement (e .fst) p q)
  at-identity

inverse-with-tail : {X Y : Type ℓ} (e : X ≃ Y)
  {x y z : X} (p : x ≡ y) (q : y ≡ z)
  {r : e .fst x ≡ e .fst z}
  (u : cong (e .fst) p ∙ cong (e .fst) q ≡ r)
  (v : sym (cong (e .fst) q) ∙ sym (cong (e .fst) p) ≡ sym r)
  → symDistr (cong (e .fst) p) (cong (e .fst) q) ∙ v ≡ cong sym u
  → congFunct (e .fst) (sym q) (sym p) ∙ v
    ≡ cong (cong (e .fst)) (sym (symDistr p q))
      ∙ cong sym (congFunct (e .fst) p q ∙ u)
inverse-with-tail e p q u v unit =
  sym (compPathl-cancel (sym s) (cneg ∙ v))
  ∙ cong (sym s ∙_) (assoc s cneg v)
  ∙ cong (λ h → sym s ∙ (h ∙ v)) (natural e p q)
  ∙ cong (sym s ∙_) (sym (assoc cpos d v))
  ∙ cong (λ h → sym s ∙ (cpos ∙ h)) unit
  ∙ cong (sym s ∙_) (sym (congFunct sym (congFunct (e .fst) p q) u))
  where
  s = cong (cong (e .fst)) (symDistr p q)
  cneg = congFunct (e .fst) (sym q) (sym p)
  cpos = cong sym (congFunct (e .fst) p q)
  d = symDistr (cong (e .fst) p) (cong (e .fst) q)
