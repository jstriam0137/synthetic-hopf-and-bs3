{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinParameterFaces where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base as F using (Fin; fromℕ; weakenFin)
open import Cubical.Data.Sigma using (Σ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit using (tt)
import HopfInvariantOne.Geometry.ColoredJoinCells as Cells
import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence as Facet
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as K
open K using (Label; old; vertex; extend; colors; cell-label; Deletion; Values)

labels : (m s : ℕ) (P : Type₀) → Iso (Label m s) (Cells.Face (colors m P) s)
Iso.fun (labels m s P) = cell-label P
Iso.inv (labels zero s P) ()
Iso.inv (labels (suc m) zero P) (inl t) = old (Iso.inv (labels m zero P) t)
Iso.inv (labels (suc m) zero P) (inr tt) = vertex
Iso.inv (labels (suc m) (suc s) P) (inl t) = old (Iso.inv (labels m (suc s) P) t)
Iso.inv (labels (suc m) (suc s) P) (inr t) = extend (Iso.inv (labels m s P) t)
Iso.sec (labels zero s P) ()
Iso.sec (labels (suc m) zero P) (inl t) = cong inl (Iso.sec (labels m zero P) t)
Iso.sec (labels (suc m) zero P) (inr tt) = refl
Iso.sec (labels (suc m) (suc s) P) (inl t) = cong inl (Iso.sec (labels m (suc s) P) t)
Iso.sec (labels (suc m) (suc s) P) (inr t) = cong inr (Iso.sec (labels m s P) t)
Iso.ret (labels (suc m) zero P) (old t) = cong old (Iso.ret (labels m zero P) t)
Iso.ret (labels (suc m) (suc s) P) (old t) = cong old (Iso.ret (labels m (suc s) P) t)
Iso.ret (labels (suc m) zero P) vertex = refl
Iso.ret (labels (suc m) (suc s) P) (extend t) = cong extend (Iso.ret (labels m s P) t)

-- The combinatorial facet interface counts from the new end of the cone.
position : {n : ℕ} → Fin n → Fin n
position {suc n} F.zero = fromℕ n
position (F.suc i) = weakenFin (position i)

selected : {m s : ℕ} (t : Label m (suc s)) (i : Fin (suc (suc s)))
  → Σ[ u ∈ Label m s ] Deletion t u (position i)
selected (old t) i = old (selected t i .fst) , K.keep (selected t i .snd)
selected (extend t) F.zero = old t , K.base t
selected {s = zero} (extend t) (F.suc F.zero) = vertex , K.apex t
selected {s = suc s} (extend t) (F.suc i) = extend (selected t i .fst) , K.side (selected t i .snd)

native : {m s : ℕ} (P : Type₀) (t : Label m s) → Values P t → Facet.Label (colors m P) s
native P t z = cell-label P t , z

native-deletion : {m s : ℕ} (P : Type₀) (t : Label m (suc s)) (i : Fin (suc (suc s))) (z : Values P t)
  → Facet.delete (colors m P) s i (native P t z)
    ≡ native P (selected t i .fst) (K.forget (selected t i .snd) P z)
native-deletion {suc m} {zero} P (old t) i z = cong (Facet.skip {P = P} (colors m P) 0) (native-deletion P t i z)
native-deletion {suc m} {suc s} P (old t) i z = cong (Facet.skip {P = P} (colors m P) (suc s)) (native-deletion P t i z)
native-deletion {s = zero} P (extend t) F.zero (z , p) = refl
native-deletion {s = suc s} P (extend t) F.zero (z , p) = refl
native-deletion {s = zero} P (extend t) (F.suc F.zero) (z , p) = refl
native-deletion {s = suc s} P (extend t) (F.suc i) (z , p) =
  cong (λ l → inr (l .fst) , l .snd , p) (native-deletion P t i z)

module At (B : Type₀) (b₀ : B) where
  module A = K.At B b₀

  forget : {m s : ℕ} (t : Label m (suc s)) (i : Fin (suc (suc s)))
    → A.Total t → A.Total (selected t i .fst)
  forget t i = A.delete (selected t i .snd)

  face-chart : {m s : ℕ} (t : Label m (suc s)) (i : Fin (suc (suc s))) (z : A.Total t)
    → A.chart (selected t i .fst) .fst (forget t i z) ≡ A.A.face (position i) (A.chart t .fst z)
  face-chart t i = A.deletion (selected t i .snd)
