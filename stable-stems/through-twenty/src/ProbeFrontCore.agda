{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontCore where

-- Split the first four relevant coordinates from the remaining
-- loop. A shift in this product is a loop in a fixed, free space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import AdamsTerms using (module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom
open import PointwiseAdem using (E)
open import Cubical.Homotopy.Loopspace using (Ω)
import MarkedSecondLayer as Layer
open import Cubical.Foundations.GroupoidLaws using (lUnit; cong-∙)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop-zero)
import ProbeTopMismatch as T₀
import EMTrackOrigin as Origin
import ProbeMatchDecode as D

L = Product∙ (K 51) (Product∙ (K 52) (Product∙ (K 53) (Product∙ (K 59) T₀.A)))
Vector = E 50 × E 51 × E 52 × E 58
module At-point (s : typ L) where
  a3 : E 51
  a3 = fst s
  a4 : E 52
  a4 = fst (snd (s))
  a5 : E 53
  a5 = fst (snd (snd (s)))
  a6 : E 59
  a6 = fst (snd (snd (snd (s))))
  rest : typ T₀.A
  rest = snd (snd (snd (snd s)))
  shift : Vector → s ≡ s
  shift u t =
    Origin.At.turn 49 a3 (fst (u)) t ,
    Origin.At.turn 50 a4 (fst (snd (u))) t ,
    Origin.At.turn 51 a5 (fst (snd (snd (u)))) t ,
    Origin.At.turn 57 a6 (snd (snd (snd u))) t , rest

high : L →∙ Ω Layer.H
fst high s j (0 , tt) = cup-loop 51 (At-point.a3 s) j
fst high s j (1 , tt) = cup-loop 52 (At-point.a4 s) j
fst high s j (2 , tt) = cup-loop 53 (At-point.a5 s) j
fst high s j (3 , tt) = cup-loop 59 (At-point.a6 s) j
fst high s j (suc (suc (suc (suc i))) , t) = At-point.rest s j (i , t)
snd high r j (0 , tt) = cup-loop-zero 51 r j
snd high r j (1 , tt) = cup-loop-zero 52 r j
snd high r j (2 , tt) = cup-loop-zero 53 r j
snd high r j (3 , tt) = cup-loop-zero 59 r j
snd high r j (suc (suc (suc (suc i))) , t) = pt T₀.T (i , t)

Tuple = E 51 × E 52 × E 53 × E 59
front : typ L → Tuple
front s = At-point.a3 s , At-point.a4 s , At-point.a5 s , At-point.a6 s
over : typ L → Tuple → typ L
over s (a , b₀ , c , d) = a , b₀ , c , d , At-point.rest s
Track : Tuple → Tuple → Type
Track (a , b₀ , c , d) (x , y , z , w) = (a ≡ x) × (b₀ ≡ y) × (c ≡ z) × (d ≡ w)
module At-input (s : typ L) (y z : Tuple) where
  open At-point s
  Δ : Track y z → Track y z → Vector
  Δ p q = Origin.At.δ 49 (fst (p)) (fst (q)) ,
    Origin.At.δ 50 (fst (snd (p))) (fst (snd (q))) ,
    Origin.At.δ 51 (fst (snd (snd (p)))) (fst (snd (snd (q)))) ,
    Origin.At.δ 57 (snd (snd (snd p))) (snd (snd (snd q)))
  module With (h : Track (front s) y) where
    route : Track y z → s ≡ over s z
    route p j = ((fst (h)) ∙ (fst (p))) j ,
      ((fst (snd (h))) ∙ (fst (snd (p)))) j ,
      ((fst (snd (snd (h)))) ∙ (fst (snd (snd (p))))) j ,
      ((snd (snd (snd h))) ∙ (snd (snd (snd p)))) j , rest
    abstract
      apply : (p q : Track y z) (v : Vector) → Δ p q ≡ v →
        shift v ∙ route q ≡ route p
      apply p q v d i j =
        (cong-∙ At-point.a3 (shift v) (route q) ∙ Origin.At.across 49 (fst (h)) (fst (p)) (fst (q))
          (fst (v)) (λ t → (fst ((d t))))) i j ,
        (cong-∙ At-point.a4 (shift v) (route q) ∙ Origin.At.across 50 (fst (snd (h))) (fst (snd (p))) (fst (snd (q)))
          (fst (snd (v))) (λ t → (fst (snd ((d t)))))) i j ,
        (cong-∙ At-point.a5 (shift v) (route q) ∙ Origin.At.across 51 (fst (snd (snd (h)))) (fst (snd (snd (p)))) (fst (snd (snd (q))))
          (fst (snd (snd (v)))) (λ t → (fst (snd (snd ((d t))))))) i j ,
        (cong-∙ At-point.a6 (shift v) (route q) ∙ Origin.At.across 57 (snd (snd (snd h))) (snd (snd (snd p))) (snd (snd (snd q)))
          (snd (snd (snd v))) (λ t → (snd (snd (snd (d t)))))) i j ,
        (cong-∙ At-point.rest (shift v) (route q) ∙ sym (lUnit (refl {x = rest}))) i j
