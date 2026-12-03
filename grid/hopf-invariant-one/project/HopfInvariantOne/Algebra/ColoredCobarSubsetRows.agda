{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarSubsetRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; [])
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset; none; omit; use; Gaps; divide; retain; write-parts)
import HopfInvariantOne.Algebra.ColoredCobarIndexedFaces as Ix
import HopfInvariantOne.Algebra.ColoredCobarWordCoordinates as Words
import HopfInvariantOne.Algebra.ColoredCobarFiniteRows as Rows
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord

enumerate : ∀ {m s} → ℕ → Subset m s → V.Vec ℕ s
enumerate j none = V.[]
enumerate j (omit p) = enumerate (suc j) p
enumerate j (use p) = j V.∷ enumerate (suc j) p

enumerate-drop : ∀ {m s} j (p : Subset m (suc s)) (i : F.Fin (suc s))
  → enumerate j (Ord.drop-vertex p i) ≡ Ix.delete (enumerate j p) i
enumerate-drop j (omit p) i = enumerate-drop (suc j) p i
enumerate-drop j (use p) F.zero = refl
enumerate-drop {s = suc s} j (use p) (F.suc i) = cong (j V.∷_) (enumerate-drop (suc j) p i)

module At (A : Type₀) (combine : A → A → List A) (Vg : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (Vg .snd) x x ≡ AbGroupStr.0g (Vg .snd)) where
  module I = Ix.At A ℕ combine Vg twice
  module R = Rows.At A Vg twice
  module G = R.G
  module W = Words.At A
  encoded : ∀ {s} → V.Vec ℕ (suc s) → V.Vec (Slot A) s → G.Colored
  encoded (c V.∷ cs) us = c , I.zip cs us
  private
    singleton : ∀ j (cs : V.Vec ℕ 0) → encoded (j V.∷ cs) V.[] ≡ (j , [])
    singleton j V.[] = refl
    prepended : ∀ {s} j (cs : V.Vec ℕ (suc s)) u us
      → G.prepend j u (encoded cs us) ≡ encoded (j V.∷ cs) (u V.∷ us)
    prepended j (d V.∷ cs) u us = refl
  raw-gaps : ∀ {m s r} j (p : Subset m (suc s)) (g : Gaps (suc s) (suc r)) (as : V.Vec A r)
    → G.raw j as (write-parts p g) ≡ encoded (enumerate j p) (W.word g as)
  raw-gaps j (omit p) g as = raw-gaps (suc j) p g as
  raw-gaps j (use p) (divide none) V.[] = sym (singleton j (enumerate (suc j) p))
  raw-gaps j (use p) (divide (divide g)) (a V.∷ as) = cong (G.prepend j (pos a)) (raw-gaps (suc j) p (divide g) as)
    ∙ prepended j (enumerate (suc j) p) (pos a) (W.word (divide g) as)
  raw-gaps j (use p) (divide (retain g)) (a V.∷ as) = cong (G.prepend j (pos a)) (raw-gaps (suc j) p (retain g) as)
    ∙ prepended j (enumerate (suc j) p) (pos a) (W.word (retain g) as)
  raw-gaps j (use p) (retain (divide g)) as = cong (G.prepend j unit) (raw-gaps (suc j) p (divide g) as)
    ∙ prepended j (enumerate (suc j) p) unit (W.word (divide g) as)
  raw-gaps j (use p) (retain (retain g)) as = cong (G.prepend j unit) (raw-gaps (suc j) p (retain g) as)
    ∙ prepended j (enumerate (suc j) p) unit (W.word (retain g) as)

  module AtColor (m j : ℕ) where
    Raw : W.BlockWord m → G.Colored
    Raw (r , x , as) = G.raw j as x
    private
      pack-read : ∀ {s} (p : Subset m (suc s)) (u : W.Categorized s)
        → Raw (W.pack p u) ≡ encoded (enumerate j p) (W.to-word u)
      pack-read p (r , g , as) = raw-gaps j p g as
      raw-word : ∀ {s} (p : Subset m (suc s)) us → Raw (W.from-word (s , p , us)) ≡ encoded (enumerate j p) us
      raw-word p us = pack-read p (W.categorize us) ∙ cong (encoded (enumerate j p)) (W.restore-word us)

    Family = (s : ℕ) → Subset m (suc s) → V.Vec (Slot A) s → Vg .fst
    values : Family → W.ColoredWord m → Vg .fst
    values f (s , p , us) = f s p us
    extend : Family → I.D.C
    extend f = R.extension m j (λ z → values f (W.to-colored z))
    private
      evaluates : ∀ {s} f (cs : V.Vec ℕ (suc s)) us → G.eval f (encoded cs us) ≡ I.read f cs us
      evaluates f (c V.∷ cs) us = refl
      exact : ∀ f z → G.eval (extend f) (Raw z) ≡ values f (W.to-colored z)
      exact f (r , x , as) = R.restrict-extension j (λ z → values f (W.to-colored z)) as x
    restriction : ∀ f {s} (p : Subset m (suc s)) us → I.read (extend f) (enumerate j p) us ≡ f s p us
    restriction f {s} p us = sym (evaluates (extend f) (enumerate j p) us)
      ∙ cong (G.eval (extend f)) (sym (raw-word p us)) ∙ exact f (W.from-word (s , p , us))
      ∙ cong (values f) (Iso.ret (W.colored-block-words m) (s , p , us))

    differential : ∀ f {s} (p : Subset m (suc (suc s))) us
      → I.read (I.D.δ (extend f)) (enumerate j p) us ≡
        I.S.sumFin (suc (suc s)) (λ i → I.face i (f s (Ord.drop-vertex p i)) us)
    differential f {s} p us = I.cobar-faces (extend f) (enumerate j p) us ∙ I.S.sum-cong (suc (suc s)) _ _
      (λ i → cong (λ h → I.face i h us) (funExt (λ ts → cong (λ cs → I.read (extend f) cs ts) (sym (enumerate-drop j p i))
        ∙ restriction f (Ord.drop-vertex p i) ts)))
