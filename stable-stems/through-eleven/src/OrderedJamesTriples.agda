{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OrderedJamesTriples where

-- Prefix a letter to a loop of pairs. Folding over the word counts
-- the increasing triples once and discards all basepoint insertions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; toSuspPointed; toΩ→fromSusp)
open import Cubical.HITs.SmashProduct using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Pushout as P
import Cubical.HITs.James.Base as W
import OrderedJamesPairs as Pairs

module On (X Y : Pointed₀) (h : (X ⋀∙ (X ⋀∙ X)) →∙ Ω Y) where
  private
    D = X ⋀∙ X
    η = toSuspPointed D
    pair : typ X → typ X → typ (Ω (Susp∙ (typ D)))
    pair x y = fst η (P.inr (x , y))

    module Two = Pairs.Pairs X (Susp∙ (typ D)) pair
      (λ x → cong (fst η) (sym (P.push (P.inl x))) ∙ snd η)
      (λ y → cong (fst η) (sym (P.push (P.inr y))) ∙ snd η)

    row : typ X → D →∙ Ω Y
    row x = (λ d → fst h (P.inr (x , d))) ,
      cong (fst h) (sym (P.push (P.inl x))) ∙ snd h

    walk : typ X → Susp (typ D) → typ Y
    walk x = fst (toΩ→fromSusp (row x))

    erase : (s : Susp (typ D)) → walk (pt X) s ≡ pt Y
    erase north = refl
    erase south = refl
    erase (merid d j) i = (cong (fst h) (sym (P.push (P.inr d))) ∙ snd h) i j

    prefix : typ X → W.James X → typ (Ω Y)
    prefix x w = cong (walk x) (Two.all-pairs w)

    base : (w : W.James X) → prefix (pt X) w ≡ refl
    base w i j = erase (Two.all-pairs w j) i

  triples : W.James X → typ (Ω Y)
  triples W.[] = refl
  triples (x W.∷ w) = prefix x w ∙ triples w
  triples (W.unit w i) = (lUnit (triples w) ∙ cong (_∙ triples w) (sym (base w))) i

  private
    one : (z : typ X) → triples (z W.∷ W.[]) ≡ refl
    one z = sym (rUnit refl)

    two : (y z : typ X) → triples (y W.∷ z W.∷ W.[]) ≡ refl
    two y z = cong₂ _∙_ (cong (cong (walk y)) (Two.one-law z)) (one z) ∙ sym (rUnit refl)

    letter : (x : typ X) (d : typ D) → cong (walk x) (fst η d) ≡ fst (row x) d
    letter x d = cong-∙ (walk x) (merid d) (sym (merid (pt D)))
      ∙ cong (fst (row x) d ∙_) (cong sym (snd (row x))) ∙ sym (rUnit _)

  abstract
    three : (x y z : typ X) → triples (x W.∷ y W.∷ z W.∷ W.[]) ≡
      fst h (P.inr (x , P.inr (y , z)))
    three x y z = cong₂ _∙_ (cong (cong (walk x)) (Two.two-law y z)
      ∙ letter x (P.inr (y , z))) (two y z) ∙ sym (rUnit _)
