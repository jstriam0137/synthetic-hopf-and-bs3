{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinParameterCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base as F using (Fin; fromℕ; weakenFin)
open import Cubical.Data.Sigma using (_×_; ΣPathP; prodIso; Σ-cong-iso-snd)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit using (tt)
import HopfInvariantOne.Geometry.ColoredJoinCells as C
import HopfInvariantOne.Geometry.ColoredJoinParameters as J

-- A label is independent of the fibers decorating its colors. Each new
-- included color is appended as the last vertex of the existing face.
data Label : ℕ → ℕ → Type₀ where
  old : {m s : ℕ} → Label m s → Label (suc m) s
  vertex : {m : ℕ} → Label (suc m) 0
  extend : {m s : ℕ} → Label m s → Label (suc m) (suc s)

colors : (m : ℕ) (P : Type₀) → List Type₀
colors zero P = []
colors (suc m) P = P ∷ colors m P

cell-label : {m s : ℕ} (P : Type₀) → Label m s → C.Face (colors m P) s
cell-label {s = zero} P (old x) = inl (cell-label P x)
cell-label {s = suc s} P (old x) = inl (cell-label P x)
cell-label P vertex = inr tt
cell-label P (extend x) = inr (cell-label P x)

Values : {m s : ℕ} (P : Type₀) → Label m s → Type₀
Values {m} {s} P t = C.parameter (colors m P) s (cell-label P t)

private
  snoc : {P : Type₀} {n : ℕ} → (Fin n → P) → P → Fin (suc n) → P
  snoc {n = zero} f x _ = x
  snoc {n = suc n} f x F.zero = f F.zero
  snoc {n = suc n} f x (F.suc j) = snoc (λ k → f (F.suc k)) x j

  snoc-old : {P : Type₀} {n : ℕ} (f : Fin n → P) (x : P) (j : Fin n)
    → snoc f x (weakenFin j) ≡ f j
  snoc-old f x F.zero = refl
  snoc-old f x (F.suc j) = snoc-old (λ k → f (F.suc k)) x j

  snoc-last : {P : Type₀} (n : ℕ) (f : Fin n → P) (x : P)
    → snoc f x (fromℕ n) ≡ x
  snoc-last zero f x = refl
  snoc-last (suc n) f x = snoc-last n (λ k → f (F.suc k)) x

  snoc-eta : {P : Type₀} (n : ℕ) (f : Fin (suc n) → P) (j : Fin (suc n))
    → snoc (λ k → f (weakenFin k)) (f (fromℕ n)) j ≡ f j
  snoc-eta zero f F.zero = refl
  snoc-eta zero f (F.suc ())
  snoc-eta (suc n) f F.zero = refl
  snoc-eta (suc n) f (F.suc j) = snoc-eta n (λ k → f (F.suc k)) j

  snoc-iso : {P : Type₀} (n : ℕ) → Iso ((Fin n → P) × P) (Fin (suc n) → P)
  Iso.fun (snoc-iso n) (f , x) = snoc f x
  Iso.inv (snoc-iso n) g = (λ i → g (weakenFin i)) , g (fromℕ n)
  Iso.sec (snoc-iso n) g = funExt (snoc-eta n g)
  Iso.ret (snoc-iso n) (f , x) = ΣPathP (funExt (snoc-old f x) , snoc-last n f x)

  singleton : {P : Type₀} → Iso P (Fin 1 → P)
  Iso.fun singleton x _ = x
  Iso.inv singleton f = f F.zero
  Iso.sec singleton f = funExt λ where
    F.zero → refl
    (F.suc ())
  Iso.ret singleton x = refl

ordered : {m s : ℕ} (P : Type₀) (t : Label m s) → Iso (Values P t) (Fin (suc s) → P)
ordered {s = zero} P (old t) = ordered P t
ordered {s = suc s} P (old t) = ordered P t
ordered P vertex = singleton
ordered {s = suc s} P (extend t) = compIso (prodIso (ordered P t) idIso) (snoc-iso (suc s))

-- Incidence witnesses track actual recursive deletions, including the apex
-- of an edge. The index records position in old-to-new vertex order.
data Deletion : {m s : ℕ} → Label m (suc s) → Label m s → Fin (suc (suc s)) → Type₀ where
  keep : {m s : ℕ} {t : Label m (suc s)} {u : Label m s} {i : Fin (suc (suc s))}
    → Deletion t u i → Deletion (old t) (old u) i
  base : {m s : ℕ} (t : Label m s) → Deletion (extend t) (old t) (fromℕ (suc s))
  apex : {m : ℕ} (t : Label m 0) → Deletion (extend t) vertex F.zero
  side : {m s : ℕ} {t : Label m (suc s)} {u : Label m s} {i : Fin (suc (suc s))}
    → Deletion t u i → Deletion (extend t) (extend u) (weakenFin i)

forget : {m s : ℕ} {t : Label m (suc s)} {u : Label m s} {i : Fin (suc (suc s))}
  → Deletion t u i → (P : Type₀) → Values P t → Values P u
forget {s = zero} (keep d) P z = forget d P z
forget {s = suc s} (keep d) P z = forget d P z
forget {s = zero} (base t) P (z , p) = z
forget {s = suc s} (base t) P (z , p) = z
forget (apex t) P (z , p) = p
forget (side d) P (z , p) = forget d P z , p

private
  omit-last : {n : ℕ} (j : Fin n) → J.omit (fromℕ n) j ≡ weakenFin j
  omit-last F.zero = refl
  omit-last (F.suc j) = cong F.suc (omit-last j)

  earlier : {P : Type₀} {n : ℕ} (i : Fin (suc n)) (f : Fin (suc n) → P) (x : P)
    (j : Fin (suc n)) → snoc (λ k → f (J.omit i k)) x j ≡ snoc f x (J.omit (weakenFin i) j)
  earlier {n = zero} F.zero f x F.zero = refl
  earlier {n = zero} F.zero f x (F.suc ())
  earlier {n = suc n} F.zero f x j = refl
  earlier {n = suc n} (F.suc i) f x F.zero = refl
  earlier {n = suc n} (F.suc i) f x (F.suc j) = earlier i (λ k → f (F.suc k)) x j

  base-lookup : {P : Type₀} {n : ℕ} (f : Fin n → P) (x : P) (j : Fin n)
    → f j ≡ snoc f x (J.omit (fromℕ n) j)
  base-lookup f x j = sym (cong (snoc f x) (omit-last j) ∙ snoc-old f x j)

coordinates-forget : {m s : ℕ} {t : Label m (suc s)} {u : Label m s} {i : Fin (suc (suc s))}
  (d : Deletion t u i) (P : Type₀) (z : Values P t) (j : Fin (suc s))
  → Iso.fun (ordered P u) (forget d P z) j ≡ Iso.fun (ordered P t) z (J.omit i j)
coordinates-forget {s = zero} (keep d) P z j = coordinates-forget d P z j
coordinates-forget {s = suc s} (keep d) P z j = coordinates-forget d P z j
coordinates-forget {s = zero} (base t) P (z , p) j = base-lookup (Iso.fun (ordered P t) z) p j
coordinates-forget {s = suc s} (base t) P (z , p) j = base-lookup (Iso.fun (ordered P t) z) p j
coordinates-forget (apex t) P (z , p) F.zero = refl
coordinates-forget (apex t) P (z , p) (F.suc ())
coordinates-forget (side {t = t} {i = i} d) P (z , p) j =
  cong (λ f → snoc f p j) (funExt (coordinates-forget d P z))
  ∙ earlier i (Iso.fun (ordered P t) z) p j

module At (B : Type₀) (b₀ : B) where
  module A = J.At B b₀

  Total : {m s : ℕ} → Label m s → Type₀
  Total t = Σ[ b ∈ B ] Values (b₀ ≡ b) t

  paths : {m s : ℕ} (t : Label m s) → Iso (Total t) (A.Parameters s)
  paths t = Σ-cong-iso-snd (λ b → ordered (b₀ ≡ b) t)

  chart : {m s : ℕ} (t : Label m s) → Total t ≃ A.Loops s
  chart {s = s} t = compEquiv (isoToEquiv (paths t)) (A.chart s)

  delete : {m s : ℕ} {t : Label m (suc s)} {u : Label m s} {i : Fin (suc (suc s))}
    → Deletion t u i → Total t → Total u
  delete d (b , z) = b , forget d (b₀ ≡ b) z

  deletion : {m s : ℕ} {t : Label m (suc s)} {u : Label m s} {i : Fin (suc (suc s))}
    (d : Deletion t u i) (z : Total t) → chart u .fst (delete d z) ≡ A.face i (chart t .fst z)
  deletion {s = s} {t} {u} {i} d (b , z) =
    cong (A.adjacent s) (ΣPathP (refl , funExt (coordinates-forget d (b₀ ≡ b) z)))
    ∙ A.delete-chart i (Iso.fun (paths t) (b , z))
