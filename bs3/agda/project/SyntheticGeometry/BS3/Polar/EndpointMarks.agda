{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.EndpointMarks where

-- Endpoints and their full half-turn equation form a contractible
-- extension of each two-point sign set.  This is ordinary singleton
-- contraction, not a proof-irrelevant replacement of the equation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.HITs.Susp using (north; south)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base

Marks : TwoPointSets → Type₀
Marks T = Σ[ k ∈ polar-coeff T ] Σ[ n ∈ (polar-point T ≡ k) ]
  Σ[ s ∈ (polar-point T ≡ k) ] (polar-halfturn T ∙ n ≡ s)

contractible : (T : TwoPointSets) → isContr (Marks T)
contractible T = isOfHLevelRespectEquiv 0 (isoToEquiv reorder)
  (isContrΣ (isContrSingl (polar-point T)) (λ x → isContrSingl (polar-halfturn T ∙ x .snd)))
  where
  reorder : Iso
    (Σ[ x ∈ singl (polar-point T) ] singl (polar-halfturn T ∙ x .snd))
    (Marks T)
  reorder .Iso.fun ((k , n) , s , p) = k , n , s , p
  reorder .Iso.inv (k , n , s , p) = (k , n) , s , p
  reorder .Iso.sec _ = refl
  reorder .Iso.ret _ = refl

Index : Type₁
Index = Σ TwoPointSets Marks

base : Index → polar-base
base (T , k , _) = T , k

read : {T : TwoPointSets} (m : Marks T) → Bool → polar-circle (T , m .fst)
read (k , n , s , p) true = n
read (k , n , s , p) false = s

endpoint : (i : Index) → Bool → polar-sphere (base i)
endpoint (T , m) b = J.inr (read {T = T} m b)

link : (i : Index) → polar-antipode (base i) (endpoint i true) ≡ endpoint i false
link (T , k , n , s , p) = cong J.inr p

normalized : (T : TwoPointSets) → Marks T
normalized T = polar-point T , polar-radius T .fst .fst north ,
  polar-radius T .fst .fst south ,
  (cong (polar-halfturn T ∙_) (polar-radius T .snd) ∙ sym (rUnit (polar-halfturn T)))

along : {T U : TwoPointSets} (p : T ≡ U) (a : Marks T) (b : Marks U)
  → Path Index (T , a) (U , b)
along {U = U} p a b = ΣPathP (p , toPathP (isContr→isProp (contractible U) (subst Marks p a) b))
