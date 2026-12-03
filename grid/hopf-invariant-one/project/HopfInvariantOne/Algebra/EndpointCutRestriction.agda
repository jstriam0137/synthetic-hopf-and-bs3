{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.EndpointCutRestriction where

-- Reading endpoint words on a subset of vertices discards all cuts
-- outside that subset. On embedded source words it gives exactly the
-- finite cut matrix of the original vertices, including multiplicity.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I

Arrow = ℕ × ℕ
Word = List Arrow

pair? : {A B : Type₀} → Maybe A → Maybe B → Maybe (A × B)
pair? nothing b = nothing
pair? (just a) nothing = nothing
pair? (just a) (just b) = just (a , b)
cons? : {A : Type₀} → Maybe A → Maybe (List A) → Maybe (List A)
cons? nothing b = nothing
cons? (just a) b = map-Maybe (a ∷_) b
all? : {A B : Type₀} → (A → Maybe B) → List A → Maybe (List B)
all? f [] = just []
all? f (x ∷ w) = cons? (f x) (all? f w)

fragments : (a b : ℕ) → Word → ℕ → Word
fragments a b w c = (c , b) ∷ (a , c) ∷ w
cuts : Word → List Word
cuts [] = []
cuts ((a , b) ∷ w) = map (fragments a b w) (I.inside a b) ++ map ((a , b) ∷_) (cuts w)

private
  functor-map : {A B C : Type₀} (f : B → C) (g : A → B) (l : List A)
    → map f (map g l) ≡ map (λ x → f (g x)) l
  functor-map f g [] = refl
  functor-map f g (a ∷ l) = cong (f (g a) ∷_) (functor-map f g l)

module Along (e : ℕ → ℕ) (p : ℕ → Maybe ℕ)
  (vert : (a : ℕ) → p (e a) ≡ just a)
  (interval : (a b : ℕ) → I.prune p (I.inside (e a) (e b)) ≡ I.inside a b) where
  embed : Arrow → Arrow
  embed (a , b) = e a , e b
  project : Arrow → Maybe Arrow
  project (a , b) = pair? (p a) (p b)
  edge-section : (a : Arrow) → project (embed a) ≡ just a
  edge-section (a , b) = cong₂ pair? (vert a) (vert b)
  word-section : (w : Word) → all? project (map embed w) ≡ just w
  word-section [] = refl
  word-section (x ∷ w) = cong₂ cons? (edge-section x) (word-section w)
  private
    frags : (a b : ℕ) (w : Word) (z : Maybe ℕ)
      → cons? (pair? z (just b)) (cons? (pair? (just a) z) (just w)) ≡ map-Maybe (fragments a b w) z
    frags a b w nothing = refl
    frags a b w (just c) = refl
    fragment-projection : (a b : ℕ) (w : Word) (i : ℕ)
      → all? project (fragments (e a) (e b) (map embed w) i) ≡ map-Maybe (fragments a b w) (p i)
    fragment-projection a b w i =
      cong₂ cons? (cong (pair? (p i)) (vert b)) (cong₂ cons? (cong (λ y → pair? y (p i)) (vert a)) (word-section w))
      ∙ frags a b w (p i)
    current : (a b : ℕ) (w : Word)
      → I.prune (all? project) (map (fragments (e a) (e b) (map embed w)) (I.inside (e a) (e b))) ≡ map (fragments a b w) (I.inside a b)
    current a b w = I.prune-map (all? project) (fragments (e a) (e b) (map embed w)) raw
      ∙ I.prune-cong (fragment-projection a b w) raw
      ∙ sym (I.map-prune (fragments a b w) p raw)
      ∙ cong (map (fragments a b w)) (interval a b)
      where raw = I.inside (e a) (e b)
  theorem : (w : Word) → I.prune (all? project) (cuts (map embed w)) ≡ cuts w
  theorem [] = refl
  theorem ((a , b) ∷ w) = I.prune-append (all? project)
    (map (fragments (e a) (e b) (map embed w)) (I.inside (e a) (e b)))
    (map (embed (a , b) ∷_) (cuts (map embed w)))
    ∙ cong₂ _++_ (current a b w)
       (I.prune-map (all? project) (embed (a , b) ∷_) (cuts (map embed w))
        ∙ I.prune-cong (λ z → cong (λ v → cons? v (all? project z)) (edge-section (a , b))) (cuts (map embed w))
        ∙ sym (I.map-prune ((a , b) ∷_) (all? project) (cuts (map embed w)))
        ∙ cong (map ((a , b) ∷_)) (theorem w))

module Gap (k r : ℕ) = Along (I.Gap.embed k r) (I.Gap.project k r) (I.Gap.retract k r) (I.Gap.interval k r)
