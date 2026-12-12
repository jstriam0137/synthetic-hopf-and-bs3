{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module MeridionalFrameCaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substComposite; subst⁻Subst)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import FirstColumnPullback using (module FirstColumn)

private
  S = S₊∙ 7
  N = pt S
  Loop = N ≡ N

-- Both poles have first column N.  Each meridian is subdivided into
-- two paths p and q.  The join of the caps uses the ordinary fibre of h.
module Caps {B : Pointed₀} (h f : S →∙ B) (p q : S₊ 6 → Loop) where
  module C = FirstColumn h f

  private
    F : S₊ 7 → Type₀
    F = C.SecondOver

  pole : F N
  pole = snd (pt C.Frames)

  anchor : fst h N ≡ fst f N
  anchor = snd pole

  -- Their first coordinate (the second vector) is the fixed vector N.
  -- The other coordinate records its projected displacement from f.
  north-rim south-rim : S₊ 6 → F N
  north-rim v = N , anchor ∙ cong (fst f) (p v)
  south-rim v = N , anchor ∙ cong (fst f) (sym (q v))

  north-cap : (v : S₊ 6) → PathP (λ i → F (p v i)) pole (north-rim v)
  north-cap v i = N , compPath-filler anchor (cong (fst f) (p v)) i

  south-cap : (v : S₊ 6) → PathP (λ i → F (q v i)) (south-rim v) pole
  south-cap v i = N , compPath-filler anchor (cong (fst f) (sym (q v))) (~ i)

  Seam : Type₀
  Seam = (v : S₊ 6) → north-rim v ≡ south-rim v

  -- A second-vector loop and a homotopy of projected paths give a seam.
  projected-seam : (r : S₊ 6 → Loop)
    → ((v : S₊ 6) → snd (north-rim v) ≡ cong (fst h) (r v) ∙ snd (south-rim v))
    → Seam
  projected-seam r t v = ΣPathP (r v , subst
    (λ g → PathP (λ i → fst h (r v i) ≡ fst f N) g (snd (south-rim v)))
    (sym (t v)) (λ i → compPath-filler' (cong (fst h) (r v)) (snd (south-rim v)) (~ i)))

  module Glue (word : S₊ 6 → Loop) (halves : (v : S₊ 6) → p v ∙ q v ≡ word v) where
    first-map : S →∙ S
    first-map .fst north = N
    first-map .fst south = N
    first-map .fst (merid v i) = word v i
    first-map .snd = refl

    private
      across : Seam → (v : S₊ 6) → PathP (λ i → F (word v i)) pole pole
      across seam v = subst (λ w → PathP (λ i → F (w i)) pole pole) (halves v)
        (compPathP' {B = F} {p = p v} {q = q v}
          (toPathP (fromPathP (north-cap v) ∙ seam v)) (south-cap v))

    second-column : Seam → (x : S₊ 7) → F (fst first-map x)
    second-column s north = pole
    second-column s south = pole
    second-column s (merid v i) = across s v i

    frame : Seam → S →∙ C.Frames
    fst (frame s) x = fst first-map x , second-column s x
    snd (frame s) = refl

    first-law : (s : Seam) → C.first ∘∙ frame s ≡ first-map
    first-law s = ΣPathP (refl , sym (rUnit refl))


    -- Conversely, a full lift gives matching cap values after choosing
    -- paths from its two pole values to our fixed second vector.
    section→seam : (t : (x : S₊ 7) → F (fst first-map x))
      → t north ≡ pole → t south ≡ pole → Seam
    section→seam t n s v =
      sym (fromPathP (north-cap v))
      ∙ sym (subst⁻Subst F (q v) (subst F (p v) pole))
      ∙ cong (subst F (sym (q v)))
        (sym (substComposite F (p v) (q v) pole)
         ∙ cong (λ w → subst F w pole) (halves v)
         ∙ cong (subst F (word v)) (sym n)
         ∙ fromPathP (λ i → t (merid v i)) ∙ s)
      ∙ fromPathP (λ i → south-cap v (~ i))

    lift→seam : ((x : F N) → PT.∥ x ≡ pole ∥₁)
      → C.Completion.FirstLift first-map → PT.∥ Seam ∥₁
    lift→seam connected (c , a) = PT.map2 (section→seam t)
      (connected (t north)) (connected (t south))
      where
      t : (x : S₊ 7) → F (fst first-map x)
      t x = subst F (λ i → fst (a i) x) (snd (fst c x))
