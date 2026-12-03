{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinFiniteFaceMatrix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as Fp
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no; isoPresDiscrete)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom; compGroupHom; makeIsGroupHom)
open import HopfInvariantOne.Geometry.ColoredJoinParameterCells using (Label; colors)
open import HopfInvariantOne.Geometry.ColoredJoinParameterFaces using (selected; labels)
open import HopfInvariantOne.Geometry.ColoredJoinWedgeProjection using (face-equality)
open import HopfInvariantOne.Geometry.ColoredJoinDistinctFacets using (distinct)
import HopfInvariantOne.Geometry.ColoredJoinLabelSum as Labels

private
  find : (n : ℕ) (P : F.Fin n → Type₀) → ((i : F.Fin n) → Dec (P i)) → Dec (Σ _ P)
  find zero P yes? = no (λ { (() , _) })
  find (suc n) P yes? with yes? F.zero
  ... | yes p = yes (F.zero , p)
  ... | no nz with find n (λ i → P (F.suc i)) (λ i → yes? (F.suc i))
  ...   | yes (i , p) = yes (F.suc i , p)
  ...   | no none = no (λ { (F.zero , p) → nz p ; (F.suc i , p) → none (i , p) })

module Sum (W : AbGroup ℓ-zero) where
  open AbGroupStr (W .snd)
  total : (n : ℕ) → (F.Fin n → W .fst) → W .fst
  total zero f = 0g
  total (suc n) f = f F.zero + total n (λ i → f (F.suc i))
  all-zero : (n : ℕ) (f : F.Fin n → W .fst) → ((i : F.Fin n) → f i ≡ 0g) → total n f ≡ 0g
  all-zero zero f off = refl
  all-zero (suc n) f off = cong₂ _+_ (off F.zero) (all-zero n _ (λ i → off (F.suc i))) ∙ +IdL _
  sparse : {n : ℕ} (i : F.Fin n) (f : F.Fin n → W .fst) →
    ((j : F.Fin n) → (j ≡ i → ⊥) → f j ≡ 0g) → total n f ≡ f i
  sparse {suc n} F.zero f off = cong (f F.zero +_) (all-zero n _ (λ j → off (F.suc j) Fp.snotz)) ∙ +IdR _
  sparse {suc n} (F.suc i) f off = cong₂ _+_ (off F.zero Fp.znots)
    (sparse i (λ j → f (F.suc j)) (λ j neg → off (F.suc j) (λ p → neg (Fp.injSucFin p)))) ∙ +IdL _
  hom : (A : AbGroup ℓ-zero) (n : ℕ) → (F.Fin n → AbGroupHom A W) → AbGroupHom A W
  hom A zero f = trivGroupHom
  hom A (suc n) f = addGroupHom A W (f F.zero) (hom A n (λ i → f (F.suc i)))
  reads : (A : AbGroup ℓ-zero) (n : ℕ) (f : F.Fin n → AbGroupHom A W) (x : A .fst) →
    hom A n f .fst x ≡ total n (λ i → f i .fst x)
  reads A zero f x = refl
  reads A (suc n) f x = cong (f F.zero .fst x +_) (reads A n (λ i → f (F.suc i)) x)

module At (m s : ℕ) (v : Label m (suc s)) (Y A W : AbGroup ℓ-zero)
  (coordinates : AbGroupEquiv Y (ΠAbGroup {X = Label m s} λ _ → A))
  (gen : Label m s → A .fst → Y .fst)
  (diag : (u : Label m s) (x : A .fst) → coordinates .fst .fst (gen u x) u ≡ x)
  (off : (u w : Label m s) (x : A .fst) → (u ≡ w → ⊥) → coordinates .fst .fst (gen u x) w ≡ AbGroupStr.0g (A .snd))
  (arrow : AbGroupHom Y W) (face : F.Fin (suc (suc s)) → AbGroupHom A W) where
  n = suc (suc s)
  label : F.Fin n → Label m s
  label i = selected v i .fst
  read : (u : Label m s) → AbGroupHom Y A
  read u .fst x = coordinates .fst .fst x u
  read u .snd = makeIsGroupHom λ x y → funExt⁻ (IsGroupHom.pres· (coordinates .snd) x y) u
  term : F.Fin n → AbGroupHom Y W
  term i = compGroupHom (read (label i)) (face i)
  predicted = Sum.hom W Y n term
  module Given (hit : (i : F.Fin n) (x : A .fst) → arrow .fst (gen (label i) x) ≡ face i .fst x)
    (miss : (u : Label m s) (x : A .fst) → ((i : F.Fin n) → u ≡ label i → ⊥) → arrow .fst (gen u x) ≡ AbGroupStr.0g (W .snd)) where
    private
      T = Label m s
      same? : Discrete T
      same? = isoPresDiscrete (invIso (labels m s Unit)) (face-equality (colors m Unit) s)
      nonmatching : (u : T) (x : A .fst) (i : F.Fin n) → (u ≡ label i → ⊥) →
        term i .fst (gen u x) ≡ AbGroupStr.0g (W .snd)
      nonmatching u x i neq = cong (face i .fst) (off u (label i) x neq) ∙ IsGroupHom.pres1 (face i .snd)
      matches : (i : F.Fin n) (x : A .fst) → predicted .fst (gen (label i) x) ≡ face i .fst x
      matches i x = Sum.reads W Y n term (gen (label i) x)
        ∙ Sum.sparse W i (λ j → term j .fst (gen (label i) x))
           (λ j neq → nonmatching (label i) x j (λ e → neq (distinct v j i (sym e))))
        ∙ cong (face i .fst) (diag (label i) x)
      basis : (u : T) (x : A .fst) → arrow .fst (gen u x) ≡ predicted .fst (gen u x)
      basis u x with find n (λ i → label i ≡ u) (λ i → same? (label i) u)
      ... | yes (i , p) = subst (λ t → arrow .fst (gen t x) ≡ predicted .fst (gen t x)) p (hit i x ∙ sym (matches i x))
      ... | no empty = miss u x (λ i p → empty (i , sym p))
        ∙ sym (Sum.reads W Y n term (gen u x) ∙ Sum.all-zero W n _ (λ i → nonmatching u x i (λ p → empty (i , sym p))))
    formula : (y : Y .fst) → arrow .fst y ≡ Sum.total W n (λ i → face i .fst (read (label i) .fst y))
    formula y = cong (arrow .fst) (sym expands) ∙ Labels.map-sum arrow m s cells
      ∙ cong (Labels.sum m s W) (funExt λ w → basis w (read w .fst y))
      ∙ sym (Labels.map-sum predicted m s cells) ∙ cong (predicted .fst) expands ∙ Sum.reads W Y n term y
      where
      cells = λ w → gen w (read w .fst y)
      expands = Labels.Reconstruct.assemble m s Y (λ _ → A) coordinates y cells (λ w → diag w (read w .fst y))
        (λ u w neq → off u w (read u .fst y) neq)
