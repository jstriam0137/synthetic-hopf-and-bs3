{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadingMapCompose where

-- Mapping preserves complete dependent-reader composition.  The first
-- coordinate is exactly congFunct; the reader uses the original slice
-- and composite-transport coherence, including their chosen fillers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.SubstCommSliceComposite as Slice
import SyntheticGeometry.BS3.Selected.SubstCompositeReindexing as Reindex

module Construction {ℓA ℓB ℓD ℓC : Level} {A : Type ℓA} {D : Type ℓD}
  (B : A → Type ℓB) (C : D → Type ℓC) (e : A → D)
  (f : (a : A) → B a → C (e a)) where
  module S = Data.Family B
  module T = Data.Family C
  module M = Data.Mapping B C e f

  composition : {s t u : S.Total} (d : S.Data s t) (v : S.Data t u)
    → M.map (S.compose d v) ≡ T.compose (M.map d) (M.map v)
  composition {s = s} {t = t} {u = u} (p , r) (q , v) =
    T.assemble {s = M.total s} {t = M.total u} (congFunct e p q) cell
    where
    a = snd s
    b = snd t
    F = f (fst u)
    G = subst C (cong e q)
    sc = substCommSlice B (C ∘ e) f (p ∙ q) a
    bc = cong F (substComposite B p q a)
    first = cong G (substCommSlice B (C ∘ e) f p a)
    second₀ = substCommSlice B (C ∘ e) f q (subst B p a)
    second₁ = substCommSlice B (C ∘ e) f q b
    middle = cong (F ∘ subst B q) r
    middle′ = cong (G ∘ f (fst t)) r
    last = cong F v
    old = substComposite (C ∘ e) p q (f (fst s) a)
    new = substComposite C (cong e p) (cong e q) (f (fst s) a)
    correction = cong (λ k → subst C k (f (fst s) a)) (congFunct e p q)
    collected = cong G (substCommSlice B (C ∘ e) f p a ∙ cong (f (fst t)) r)

    naturality : second₀ ∙ middle ≡ middle′ ∙ second₁
    naturality = sym (Square→compPath
      (λ i j → substCommSlice B (C ∘ e) f q (r i) j))

    regroup : (old ∙ first ∙ second₀) ∙ middle ∙ last
      ≡ old ∙ (first ∙ middle′) ∙ second₁ ∙ last
    regroup = sym (assoc old (first ∙ second₀) (middle ∙ last))
      ∙ cong (old ∙_)
        (sym (assoc first second₀ (middle ∙ last))
        ∙ cong (first ∙_)
          (assoc second₀ middle last
          ∙ cong (_∙ last) naturality
          ∙ sym (assoc middle′ second₁ last))
        ∙ assoc first middle′ (second₁ ∙ last))

    cell : sc ∙ cong F
        (substComposite B p q a ∙ cong (subst B q) r ∙ v)
      ≡ correction ∙ new ∙ collected ∙ second₁ ∙ last
    cell = cong (sc ∙_)
        (congFunct F (substComposite B p q a) (cong (subst B q) r ∙ v)
        ∙ cong (bc ∙_) (congFunct F (cong (subst B q) r) v))
      ∙ assoc sc bc (middle ∙ last)
      ∙ cong (_∙ middle ∙ last) (Slice.composite B (C ∘ e) f p q a)
      ∙ regroup
      ∙ cong (λ h → old ∙ h ∙ second₁ ∙ last)
        (sym (congFunct G (substCommSlice B (C ∘ e) f p a)
          (cong (f (fst t)) r)))
      ∙ cong (_∙ collected ∙ second₁ ∙ last) (Reindex.reindex e C p q (f (fst s) a))
      ∙ sym (assoc correction new (collected ∙ second₁ ∙ last))
