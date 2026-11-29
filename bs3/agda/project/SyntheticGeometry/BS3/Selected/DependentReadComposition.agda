{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadComposition where

-- Read the dependent component of a composed total-space path.  The
-- witnesses are the literal fromPathP, congFunct and substComposite.
-- A dependent section is a slice map from the constant unit family, so
-- the already checked slice-composition and reindexing cubes apply.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import SyntheticGeometry.BS3.Selected.SubstCommSliceComposite as Composite
import SyntheticGeometry.BS3.Selected.SubstCompositeReindexing as Reindex

module Construction {ℓA ℓB : Level} {A : Type ℓA} (B : A → Type ℓB) where
  Total = Σ A B

  private
    Constant : Total → Type₀
    Constant _ = Unit
    Endpoint : Total → Type ℓB
    Endpoint s = B (fst s)
    section : (s : Total) → Constant s → Endpoint s
    section s _ = snd s

  read : {s t : Total} (h : s ≡ t)
    → subst B (cong fst h) (snd s) ≡ snd t
  read h = fromPathP (λ i → snd (h i))

  read-as-slice : {s t : Total} (h : s ≡ t)
    → read h ≡ substCommSlice Constant Endpoint section h tt
  read-as-slice h = refl

  composition : {s t u : Total} (h : s ≡ t) (q : t ≡ u)
    → read (h ∙ q)
      ≡ cong (λ r → subst B r (snd s)) (congFunct fst h q)
        ∙ substComposite B (cong fst h) (cong fst q) (snd s)
        ∙ cong (subst B (cong fst q)) (read h) ∙ read q
  composition {s = s} h q = rUnit (read (h ∙ q))
    ∙ Composite.composite Constant Endpoint section h q tt
    ∙ cong (λ p → p ∙ cong (subst B (cong fst q)) (read h) ∙ read q)
        (Reindex.reindex fst B h q (snd s))
    ∙ sym (assoc
        (cong (λ r → subst B r (snd s)) (congFunct fst h q))
        (substComposite B (cong fst h) (cong fst q) (snd s))
        (cong (subst B (cong fst q)) (read h) ∙ read q))

open Construction public using (read; composition)
