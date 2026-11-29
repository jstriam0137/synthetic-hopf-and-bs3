{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadingUnits where

-- Exact identity readings and frame reindexing in the whole dependent
-- reading space. Their first projections are the original unit paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.SubstCompositeUnits as Units
import SyntheticGeometry.BS3.Selected.TransportReflNaturality as Hold

module Family {ℓA ℓB : Level} {A : Type ℓA} (B : A → Type ℓB) where
  module D = Data.Family B
  identity : (s : D.Total) → D.Data s s
  identity s = refl , transportRefl (snd s)

  left : {s t : D.Total} (d : D.Data s t) → D.compose (identity s) d ≡ d
  left {s = s} {t = t} (p , r) = D.assemble {s = s} {t = t} (sym (lUnit p))
    (assoc (substComposite B refl p (snd s))
      (cong (subst B p) (transportRefl (snd s))) r
    ∙ cong (_∙ r) (Units.left B p (snd s)))
  right : {s t : D.Total} (d : D.Data s t) → D.compose d (identity t) ≡ d
  right {s = s} {t = t} (p , r) = D.assemble {s = s} {t = t} (sym (rUnit p))
    (cong (substComposite B p refl (snd s) ∙_) (Hold.natural r)
    ∙ assoc (substComposite B p refl (snd s)) (transportRefl (subst B p (snd s))) r
    ∙ cong (_∙ r) (Units.right B p (snd s)))

  retarget : {s t : D.Total} (d : D.Data s t) {q : fst s ≡ fst t}
    → fst d ≡ q → D.Data s t
  retarget {s = s} d {q = q} H = q ,
    sym (cong (λ p → subst B p (snd s)) H) ∙ snd d
  retarget-path : {s t : D.Total} (d : D.Data s t) {q : fst s ≡ fst t}
    (H : fst d ≡ q) → d ≡ retarget d H
  retarget-path {s = s} {t = t} d H = D.assemble {s = s} {t = t} H
    (sym (compPathl-cancel (cong (λ p → subst B p (snd s)) H) (snd d)))
