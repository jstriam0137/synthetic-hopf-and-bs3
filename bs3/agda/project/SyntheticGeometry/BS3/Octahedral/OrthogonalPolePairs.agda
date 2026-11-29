{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.OrthogonalPolePairs where

-- Ordered signed poles on distinct axes form the actual free transitive
-- 24-element rotation orbit, and its torsor total is contractible.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_; _and_; false≢true)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.Data.Empty as Empty
import SyntheticGeometry.BS3.Octahedral.FiniteCheck as FC
import SyntheticGeometry.BS3.Octahedral.BooleanReflection as B
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.LowerGeometry.RigidOrbit as Rigid

Pair : Type₀
Pair = Σ[ v ∈ A.Vertex ] Σ[ w ∈ A.Vertex ] ¬ (v .fst ≡ w .fst)

private
  north east : A.Vertex
  north = A.z-axis , true
  east = A.x-axis , true
  axis-apart : ¬ (A.z-axis ≡ A.x-axis)
  axis-apart p = false≢true (sym (cong (FC.eq-fin 3 A.z-axis) p))
  pair : R.Rotation → Pair
  pair r = R.act r north , R.act r east , λ p → axis-apart
    (invEq (congEquiv (R.rotation-axis-equiv r))
      (sym (R.action-projects r north) ∙ p ∙ R.action-projects r east))

  pair-eqb : (A.Vertex × A.Vertex) → (A.Vertex × A.Vertex) → Bool
  pair-eqb (v , w) (v' , w') = A.vertex-eqb v v' and A.vertex-eqb w w'
  pair-eqb-sound : (p q : A.Vertex × A.Vertex) → pair-eqb p q ≡ true → p ≡ q
  pair-eqb-sound (v , w) (v' , w') h = cong₂ _,_
    (A.vertex-eqb-sound v v' (FC.both-true _ _ h .fst))
    (A.vertex-eqb-sound w w' (FC.both-true _ _ h .snd))
  raw : R.Rotation → A.Vertex × A.Vertex
  raw r = R.act r north , R.act r east
  search : (n : ℕ) → (FC.Fin n → R.Rotation) → (R.Rotation → Bool) → R.Rotation
  search zero f test = R.identity
  search (suc n) f test = if test (f FC.fzero) then f FC.fzero
    else search n (f ∘ FC.fsuc) test
  separate : (i j : A.Axis) → ¬ (i ≡ j) → (q : Bool)
    → (if FC.eq-fin 3 i j then true else q) ≡ true → q ≡ true
  separate i j n q h with FC.eq-fin 3 i j | FC.eq-fin-sound 3 i j
  ... | true | sound = Empty.rec (n (sound refl))
  ... | false | sound = h

  abstract
    carrying : A.Vertex → A.Vertex → R.Rotation
    carrying (i , s) (j , t) with FC.toℕ i | FC.toℕ j | s | t
    ... | 0 | 0 | true | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | 0 | 0 | true | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | 0 | 0 | false | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | 0 | 0 | false | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | 0 | 1 | true | true = FC.literal 2 1 , FC.literal 1 0 , FC.literal 3 0
    ... | 0 | 1 | true | false = FC.literal 2 1 , FC.literal 1 1 , FC.literal 3 1
    ... | 0 | 1 | false | true = FC.literal 2 1 , FC.literal 1 1 , FC.literal 3 3
    ... | 0 | 1 | false | false = FC.literal 2 1 , FC.literal 1 0 , FC.literal 3 2
    ... | 0 | _ | true | true = FC.literal 2 2 , FC.literal 1 0 , FC.literal 3 3
    ... | 0 | _ | true | false = FC.literal 2 2 , FC.literal 1 1 , FC.literal 3 2
    ... | 0 | _ | false | true = FC.literal 2 2 , FC.literal 1 0 , FC.literal 3 1
    ... | 0 | _ | false | false = FC.literal 2 2 , FC.literal 1 1 , FC.literal 3 0
    ... | 1 | 0 | true | true = FC.literal 2 1 , FC.literal 1 1 , FC.literal 3 2
    ... | 1 | 0 | true | false = FC.literal 2 1 , FC.literal 1 0 , FC.literal 3 1
    ... | 1 | 0 | false | true = FC.literal 2 1 , FC.literal 1 0 , FC.literal 3 3
    ... | 1 | 0 | false | false = FC.literal 2 1 , FC.literal 1 1 , FC.literal 3 0
    ... | 1 | 1 | true | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | 1 | 1 | true | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | 1 | 1 | false | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | 1 | 1 | false | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | 1 | _ | true | true = FC.literal 2 2 , FC.literal 1 0 , FC.literal 3 0
    ... | 1 | _ | true | false = FC.literal 2 2 , FC.literal 1 1 , FC.literal 3 3
    ... | 1 | _ | false | true = FC.literal 2 2 , FC.literal 1 0 , FC.literal 3 2
    ... | 1 | _ | false | false = FC.literal 2 2 , FC.literal 1 1 , FC.literal 3 1
    ... | _ | 0 | true | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | _ | 0 | true | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 2
    ... | _ | 0 | false | true = FC.literal 2 0 , FC.literal 1 1 , FC.literal 3 1
    ... | _ | 0 | false | false = FC.literal 2 0 , FC.literal 1 1 , FC.literal 3 3
    ... | _ | 1 | true | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 1
    ... | _ | 1 | true | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 3
    ... | _ | 1 | false | true = FC.literal 2 0 , FC.literal 1 1 , FC.literal 3 2
    ... | _ | 1 | false | false = FC.literal 2 0 , FC.literal 1 1 , FC.literal 3 0
    ... | _ | _ | true | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | _ | _ | true | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | _ | _ | false | true = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    ... | _ | _ | false | false = FC.literal 2 0 , FC.literal 1 0 , FC.literal 3 0
    carries-test : (v w : A.Vertex)
      → (if FC.eq-fin 3 (v .fst) (w .fst) then true
         else pair-eqb (raw (carrying v w)) (v , w)) ≡ true
    carries-test v w = B.check-equality (B.product-exhaustion A.vertex-exhaustion A.vertex-exhaustion)
      B.bool-eqb B.bool-eqb-sound
      (λ { (v , w) → if FC.eq-fin 3 (v .fst) (w .fst) then true
         else pair-eqb (raw (carrying v w)) (v , w) }) (λ _ → true) refl (v , w)
    carries : (p : Pair) → pair (carrying (p .fst) (p .snd .fst)) ≡ p
    carries (v , w , n) i = raw-path i .fst , raw-path i .snd ,
      isProp→PathP (λ i → isProp¬ (raw-path i .fst .fst ≡ raw-path i .snd .fst))
        (pair (carrying v w) .snd .snd) n i
      where
      raw-path : raw (carrying v w) ≡ (v , w)
      raw-path = pair-eqb-sound _ _ (separate _ _ n _ (carries-test v w))
    unique : (r : R.Rotation) → carrying (raw r .fst) (raw r .snd) ≡ r
    unique = B.check-equality R.rotation-exhaustion R.rotation-eqb R.rotation-eqb-sound
      (λ r → carrying (raw r .fst) (raw r .snd)) (idfun _) refl

orbit : R.Rotation ≃ Pair
orbit = isoToEquiv (iso pair (λ p → carrying (p .fst) (p .snd .fst)) carries unique)

Marked : C.Base → Type₀
Marked U = Σ[ v ∈ C.Vertices U ] Σ[ w ∈ C.Vertices U ]
  ¬ (C.forget-sign U v ≡ C.forget-sign U w)

private
  coordinate : Marked C.origin ≃ Pair
  coordinate = Σ-cong-equiv C.vertices-at-origin λ v →
    Σ-cong-equiv C.vertices-at-origin λ w → propBiimpl→Equiv (isProp¬ _) (isProp¬ _)
      (λ n p → n (invEq (congEquiv C.axes-at-origin) p))
      (λ n p → n (cong (C.axes-at-origin .fst) p))
  initial : Marked C.origin
  initial = invEq coordinate (north , east , axis-apart)
  monodromy : (r : R.Rotation) → coordinate .fst (subst Marked (C.T.turn r) initial) ≡ pair r
  monodromy r i = first i , second i ,
    isProp→PathP (λ i → isProp¬ (first i .fst ≡ second i .fst))
      (coordinate .fst (subst Marked (C.T.turn r) initial) .snd .snd) (pair r .snd .snd) i
    where
    first = C.vertex-monodromy r (initial .fst)
      ∙ cong (R.act r) (cong fst (secEq coordinate (north , east , axis-apart)))
    second = C.vertex-monodromy r (initial .snd .fst)
      ∙ cong (R.act r) (cong (λ z → z .snd .fst) (secEq coordinate (north , east , axis-apart)))

module Total = Rigid.Contract Marked initial Pair coordinate orbit monodromy using (contraction)

pairs-contractible : isContr (Σ C.Base Marked)
pairs-contractible = Total.contraction
