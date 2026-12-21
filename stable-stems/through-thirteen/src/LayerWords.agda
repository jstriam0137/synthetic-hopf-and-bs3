{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LayerWords where

-- Linear Steenrod expressions on a finite family of homogeneous classes.
-- Check an identity one generator at a time by Adem reduction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; move4)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; 0ₕ∙)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red
import HopfInvariantOne.Geometry.ExpressionsIntoTotal as Raw
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.SteenrodSource.TotalSquares as Ops
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Algebra.AdemWordCancellation as C
open import HopfInvariantOne.Algebra.PrimaryAdem using (SquareAction)
open IsGroupHom

H : ℕ → Pointed₀ → Type₀
H n X = coHomRed n ℤ/2 X
module A (X : Pointed₀) (n : ℕ) = AbGroupStr (snd (coHomRedGr n ℤ/2 X))

δ : {n : ℕ} → Fin n → Fin n → List Word
δ {suc n} (0 , _) (0 , _) = [] ∷ []
δ {suc n} (0 , _) (suc j , _) = []
δ {suc n} (suc i , _) (0 , _) = []
δ {suc n} (suc i , p) (suc j , q) = δ {n} (i , p) (j , q)

module Layer {n : ℕ} (d : Fin n → ℕ) where
  open Gr.Expressions (Fin n) d public
  prefix : ℕ → List Word → List Word
  prefix i = map (i ∷_)

  words : {k : ℕ} → (Fin n → List Word) → Term k → List Word
  words col zero-term = []
  words col (generator j) = col j
  words col (square i a) = prefix i (words col a)
  words col (sum a b) = words col a ++ words col b

  Good : {k : ℕ} → Term k → Type₀
  Good t = (i : Fin n) → C.normal-parity 10 (words (δ i) t) ≡ []

  module Sem (M : AbGroup ℓ-zero) (act : SquareAction M)
    (two : (x : fst M) → AbGroupStr._+_ (snd M) x x ≡ AbGroupStr.0g (snd M)) where
    private
      module G = AbGroupStr (snd M)
      open SquareAction act using (Sq)
      module S = C.At M act two
      open S.With using (read)
      V = fst M
      sq : ℕ → V → V
      sq i = fst (Sq i)
    ev : (Fin n → V) → {k : ℕ} → Term k → V
    ev g zero-term = G.0g
    ev g (generator j) = g j
    ev g (square i a) = sq i (ev g a)
    ev g (sum a b) = ev g a G.+ ev g b
    private
      plus : (x : V) (us vs : List Word) → read x us G.+ read x vs ≡ read x (us ++ vs)
      plus x [] vs = G.+IdL _
      plus x (u ∷ us) vs = sym (G.+Assoc _ _ _) ∙ cong (_ G.+_) (plus x us vs)

      shift : (x : V) (i : ℕ) (ws : List Word) → sq i (read x ws) ≡ read x (prefix i ws)
      shift x i [] = pres1 (snd (Sq i))
      shift x i (w ∷ ws) = pres· (snd (Sq i)) _ _ ∙ cong (_ G.+_) (shift x i ws)

      column : (x : V) (f : Fin n → List Word) {k : ℕ} (t : Term k) →
        ev (λ i → read x (f i)) t ≡ read x (words f t)
      column x f zero-term = refl
      column x f (generator j) = refl
      column x f (square i a) = cong (sq i) (column x f a) ∙ shift x i (words f a)
      column x f (sum a b) = cong₂ G._+_ (column x f a) (column x f b) ∙ plus x (words f a) (words f b)

      linear : (u v : Fin n → V) {k : ℕ} (t : Term k) →
        ev (λ i → u i G.+ v i) t ≡ ev u t G.+ ev v t
      linear u v zero-term = sym (G.+IdL _)
      linear u v (generator j) = refl
      linear u v (square i a) = cong (sq i) (linear u v a) ∙ pres· (snd (Sq i)) _ _
      linear u v (sum a b) = cong₂ G._+_ (linear u v a) (linear u v b)
        ∙ move4 _ _ _ _ G._+_ G.+Assoc G.+Comm

      cancel : (x : V) {y z : V} → x G.+ y ≡ x G.+ z → y ≡ z
      cancel x {y} {z} p = sym (G.+IdL y) ∙ cong (G._+ y) (sym (two x))
        ∙ sym (G.+Assoc x x y) ∙ cong (x G.+_) p ∙ G.+Assoc x x z
        ∙ cong (G._+ z) (two x) ∙ G.+IdL z

      axes : (m : ℕ) (F : (Fin m → V) → V)
        (add : (u v : Fin m → V) → F (λ i → u i G.+ v i) ≡ F u G.+ F v)
        (test : (i : Fin m) (x : V) → F (λ j → read x (δ i j)) ≡ G.0g)
        (u : Fin m → V) → F u ≡ G.0g
      axes zero F add test u = cancel (F u) (sym (add u u)
        ∙ cong F (funExt λ { (zero , ()) ; (suc _ , ()) }) ∙ sym (G.+IdR _))
      axes (suc m) F add test u = cong F (funExt decompose)
        ∙ add first (rest tail) ∙ cong₂ G._+_ (test fzero (u fzero))
          (axes m (λ v → F (rest v)) plus-tail on-tail tail) ∙ G.+IdL _
        where
        first = λ j → read (u fzero) (δ fzero j)
        tail = λ i → u (fsuc i)
        rest : (Fin m → V) → Fin (suc m) → V
        rest v (0 , _) = G.0g
        rest v (suc i , p) = v (i , p)
        decompose : (i : Fin (suc m)) → u i ≡ first i G.+ rest tail i
        decompose (0 , _) = sym (G.+IdR _ ∙ G.+IdR _)
        decompose (suc i , p) = sym (G.+IdL _)
        plus-tail : (v w : Fin m → V) → F (rest (λ i → v i G.+ w i)) ≡ F (rest v) G.+ F (rest w)
        plus-tail v w = cong F (funExt λ { (0 , _) → sym (G.+IdL _) ; (suc i , p) → refl })
          ∙ add (rest v) (rest w)
        on-tail : (i : Fin m) (x : V) → F (rest (λ j → read x (δ i j))) ≡ G.0g
        on-tail (i , p) x = cong F (funExt λ { (0 , _) → refl ; (suc j , q) → refl })
          ∙ test (suc i , p) x

    abstract
      van : {k : ℕ} (t : Term k) → Good t → (g : Fin n → V) → ev g t ≡ G.0g
      van t p g = axes n (λ v → ev v t) (λ v w → linear v w t)
          (λ i x → column x (δ i) t ∙ S.With.cancels x 10 _ (p i)) g
      eq : {k : ℕ} (t u : Term k) → Good (sum t u) → (g : Fin n → V) → ev g t ≡ ev g u
      eq t u p g = cancel (ev g t) (two _ ∙ sym (van (sum t u) p g))

  module At (X : Pointed₀) where
    private
      module T = Ops.Construction (typ X)
      module G = AbGroupStr (snd T.total)
      module R = Red.At X
      module M = Sem T.total (Adem.Construction.action (typ X)) (Exp.At.double-zero (typ X))
      inputs : Generators (CohomologySquares X) → Fin n → fst T.total
      inputs g i = fst (R.embed (d i)) (g i)
      compare : (g : Generators (CohomologySquares X)) {k : ℕ} (t : Term k) →
        fst (R.embed k) (evaluate (CohomologySquares X) g t) ≡ M.ev (inputs g) t
      compare g {k} zero-term = pres1 (snd (R.embed k))
      compare g (generator i) = refl
      compare g {k} (sum t u) = pres· (snd (R.embed k)) _ _ ∙ cong₂ G._+_ (compare g t) (compare g u)
      compare g (square {k} i t) = R.square k i _ ∙ cong (fst (T.Sq i)) (compare g t)
    abstract
      vanishes : {k : ℕ} (t : Term k) → Good t → (g : Generators (CohomologySquares X)) →
        evaluate (CohomologySquares X) g t ≡ 0ₕ∙ k
      vanishes {k} t p g = R.faithful k _ _ (compare g t ∙ M.van t p (inputs g) ∙ sym (pres1 (snd (R.embed k))))
      equal : {k : ℕ} (t u : Term k) → Good (sum t u) → (g : Generators (CohomologySquares X)) →
        evaluate (CohomologySquares X) g t ≡ evaluate (CohomologySquares X) g u
      equal {k} t u p g = R.faithful k _ _ (compare g t ∙ M.eq t u p (inputs g) ∙ sym (compare g u))
