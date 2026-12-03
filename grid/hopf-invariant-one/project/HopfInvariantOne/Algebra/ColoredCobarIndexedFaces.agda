{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarIndexedFaces where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot)
import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap as Raw
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum

delete : ∀ {A : Type₀} {r} → V.Vec A (suc r) → F.Fin (suc r) → V.Vec A r
delete (a V.∷ as) F.zero = as
delete {r = suc r} (a V.∷ as) (F.suc i) = a V.∷ delete as i

module At (A Color : Type₀) (combine : A → A → List A) (G : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) where
  module D = Raw.At A Color combine G twice
  module S = Sum.Summation G
  open AbGroupStr (G .snd) using (0g; _+_; +IdR)
  zip : ∀ {s} → V.Vec Color s → V.Vec (Slot A) s → D.Row
  zip V.[] V.[] = []
  zip (c V.∷ cs) (u V.∷ us) = (u , c) ∷ zip cs us
  read : ∀ {s} → D.C → V.Vec Color (suc s) → V.Vec (Slot A) s → G .fst
  read f (c V.∷ cs) us = f c (zip cs us)

  after-first : ∀ {s} → F.Fin (suc s) → (V.Vec (Slot A) s → G .fst)
    → Slot A → V.Vec (Slot A) s → G .fst
  after-first {zero} F.zero h u V.[] = D.endpoint u (h V.[])
  after-first {suc s} F.zero h u (v V.∷ us) = D.product u v (λ k → h (k V.∷ us))
  after-first {suc s} (F.suc i) h u (v V.∷ us) = after-first i (λ ts → h (u V.∷ ts)) v us
  face : ∀ {s} → F.Fin (suc (suc s)) → (V.Vec (Slot A) s → G .fst) → V.Vec (Slot A) (suc s) → G .fst
  face F.zero h (u V.∷ us) = D.endpoint u (h us)
  face (F.suc i) h (u V.∷ us) = after-first i h u us

  private
    prefix : D.C → Color → Slot A → D.C
    prefix f c u d ys = f c ((u , d) ∷ ys)
    prefixed : ∀ {s} f c u (cs : V.Vec Color (suc s)) ts
      → read (prefix f c u) cs ts ≡ read f (c V.∷ cs) (u V.∷ ts)
    prefixed f c u (d V.∷ cs) ts = refl
    rest : ∀ {s} f c d (cs : V.Vec Color s) u us →
      D.rest f c u d (zip cs us) ≡ S.sumFin (suc s) (λ i →
        after-first i (read f (c V.∷ delete (d V.∷ cs) i)) u us)
    rest f c d V.[] u V.[] = sym (+IdR _)
    rest f c d (e V.∷ cs) u (v V.∷ us) = cong₂ _+_ refl
      (rest (prefix f c u) d e cs v us ∙ S.sum-cong _ _ _ (λ i →
        cong (λ h → after-first i h v us) (funExt (prefixed f c u (d V.∷ delete (e V.∷ cs) i)))))

  cobar-faces : ∀ {s} f (cs : V.Vec Color (suc (suc s))) us
    → read (D.δ f) cs us ≡ S.sumFin (suc (suc s)) (λ i → face i (read f (delete cs i)) us)
  cobar-faces f (c V.∷ d V.∷ cs) (u V.∷ us) = cong (D.endpoint u (f d (zip cs us)) +_) (rest f c d cs u us)
