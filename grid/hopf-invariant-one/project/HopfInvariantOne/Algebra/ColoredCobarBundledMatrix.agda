{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarBundledMatrix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset)
open import HopfInvariantOne.Algebra.ColoredCobarSubsetRows using (enumerate; enumerate-drop)
import HopfInvariantOne.Algebra.ColoredCobarBundledRows as Rows
import HopfInvariantOne.Algebra.ColoredCobarSubsetRows as Face
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  module B = Rows.At A combine V twice m
  module F = Face.At A combine V twice
  module W = B.W
  module R = B.R
  module I = F.I
  open Iso (W.colored-block-words m) renaming (fun to pack; inv to unpack; sec to packed; ret to unpacked)
  private
    reindex : AbGroupEquiv (ΠAbGroup {X = W.BlockWord m} (λ _ → V)) (ΠAbGroup {X = W.ColoredWord m} (λ _ → V))
    reindex .fst = isoToEquiv (iso (λ f v → f (pack v)) (λ g z → g (unpack z))
      (λ g → funExt (λ v → cong g (unpacked v))) (λ f → funExt (λ z → cong f (packed z))))
    reindex .snd = makeIsGroupHom (λ _ _ → refl)
  coordinates = compGroupEquiv B.rows reindex
    where open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  read = coordinates .fst .fst

  private
    raw : W.BlockWord m → F.G.Colored
    raw (k , t , as) = F.G.raw zero as t
    raw-pack : ∀ {s} (p : Subset m (suc s)) (c : W.Categorized s) → raw (W.pack p c) ≡ F.encoded (enumerate zero p) (W.to-word c)
    raw-pack p (r , g , ts) = F.raw-gaps 0 p g ts
    raw-words : ∀ {s} (p : Subset m (suc s)) us → raw (pack (s , p , us)) ≡ F.encoded (enumerate zero p) us
    raw-words p us = raw-pack p (W.categorize us) ∙ cong (F.encoded (enumerate zero p)) (W.restore-word us)
    eval : ∀ {s} f (cs : Vec.Vec ℕ (suc s)) us → F.G.eval f (F.encoded cs us) ≡ I.read f cs us
    eval f (c Vec.∷ cs) us = refl
    on-block : ∀ h (z : W.BlockWord m) → B.view (R.read zero m h) z ≡ F.G.eval h (raw z)
    on-block h (k , x , ts) = B.at-read h (Rows.inside x) ts x
  on-raw : ∀ h {s} (p : Subset m (suc s)) us → read (R.read zero m h) (s , p , us) ≡ I.read h (enumerate 0 p) us
  on-raw h {s} p us = on-block h (pack (s , p , us)) ∙ cong (F.G.eval h) (raw-words p us) ∙ eval h (enumerate 0 p) us

  matrix : ∀ c {s} (p : Subset m (suc (suc s))) us → read (R.K.δ c) (suc s , p , us)
    ≡ I.S.sumFin (suc (suc s)) (λ i → I.face i (λ ts → read c (s , Ord.drop-vertex p i , ts)) us)
  matrix c {s} p us = cong (λ z → read (R.K.δ z) (suc s , p , us)) (sym (R.read-expand c))
    ∙ cong (λ z → read z (suc s , p , us)) (R.differential h) ∙ on-raw (I.D.δ h) p us ∙ I.cobar-faces h (enumerate 0 p) us
    ∙ I.S.sum-cong (suc (suc s)) _ _ (λ i → cong (λ f → I.face i f us) (funExt (λ ts →
        cong (λ cs → I.read h cs ts) (sym (enumerate-drop 0 p i)) ∙ sym (on-raw h (Ord.drop-vertex p i) ts)
        ∙ cong (λ z → read z (s , Ord.drop-vertex p i , ts)) (R.read-expand c))))
    where h = R.expand c
