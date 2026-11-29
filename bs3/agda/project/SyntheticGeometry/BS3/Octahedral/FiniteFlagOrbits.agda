{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FiniteFlagOrbits where

-- Finiteness of actual moving chamber orbits.  Freeness is derived from
-- two distinct signed corners, not from the cardinality of a model.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Transport
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not; _and_; false≢true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.SumFin using (SumFin≃Fin)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.FiniteOrbits as Finite
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.FiniteCheck as FC
import SyntheticGeometry.BS3.Octahedral.BooleanReflection as BR
import SyntheticGeometry.BS3.TorsorFundamentalGroup as Fundamental
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates

module Read = Fundamental.Reader R.rotation-group

finite-recursive : (n : ℕ) → isFinSet (FC.Fin n)
finite-recursive n = n , PT.∣ compEquiv (FC.ordinal-equiv n) (invEquiv (SumFin≃Fin n)) ∣₁

rotations-finite : isFinSet R.Rotation
rotations-finite = 24 , PT.∣ compEquiv R.rotation-order (invEquiv (SumFin≃Fin 24)) ∣₁

loops-finite : isFinSet (C.origin ≡ C.origin)
loops-finite = EquivPresIsFinSet Read.turn-equiv rotations-finite

private
  eq-axis-self : (i : A.Axis) → FC.eq-fin 3 i i ≡ true
  eq-axis-self = BR.check-equality (BR.fin-exhaustion 3) BR.bool-eqb BR.bool-eqb-sound
    (λ i → FC.eq-fin 3 i i) (λ _ → true) refl
  eq-vertex-self : (v : A.Vertex) → A.vertex-eqb v v ≡ true
  eq-vertex-self = BR.check-equality A.vertex-exhaustion BR.bool-eqb BR.bool-eqb-sound
    (λ v → A.vertex-eqb v v) (λ _ → true) refl
  different-axes : (i j : A.Axis) → ¬ (i ≡ j) → not (FC.eq-fin 3 i j) ≡ true
  different-axes i j n = decide (FC.eq-fin 3 i j) refl
    where
    decide : (b : Bool) → FC.eq-fin 3 i j ≡ b → not b ≡ true
    decide true h = Empty.rec (n (FC.eq-fin-sound 3 i j h))
    decide false h = refl

  fixed-test : R.Rotation → A.Vertex → A.Vertex → Bool
  fixed-test r v w = BR.implies
    (not (FC.eq-fin 3 (v .fst) (w .fst)) and
      (A.vertex-eqb (R.act r v) v and A.vertex-eqb (R.act r w) w))
    (R.rotation-eqb r R.identity)

  fixed-test-true : (r : R.Rotation) (v w : A.Vertex) → fixed-test r v w ≡ true
  fixed-test-true r v w = BR.Exhaustion.sound
    (BR.product-exhaustion R.rotation-exhaustion
      (BR.product-exhaustion A.vertex-exhaustion A.vertex-exhaustion))
    (λ { (r , v , w) → fixed-test r v w }) refl (r , v , w)

two-corners-determine-rotation : (r : R.Rotation) (v w : A.Vertex)
  → ¬ (v .fst ≡ w .fst) → R.act r v ≡ v → R.act r w ≡ w → r ≡ R.identity
two-corners-determine-rotation r v w apart fixed-v fixed-w = R.rotation-eqb-sound r R.identity
  (BR.implies-sound _ _ (fixed-test-true r v w)
    (cong₂ _and_ (different-axes _ _ apart)
      (cong₂ _and_ (cong (λ z → A.vertex-eqb z v) fixed-v ∙ eq-vertex-self v)
        (cong (λ z → A.vertex-eqb z w) fixed-w ∙ eq-vertex-self w))))

turn-identity : C.T.turn R.identity ≡ refl
turn-identity = invEq (congEquiv C.T.torsor-loops)
  (Read.carried (C.T.turn R.identity) ∙ Read.turn-is-inverse R.identity
    ∙ sym (substRefl {B = C.T.carrier} R.identity) ∙ sym (Read.carried refl))

selection-transport : {ℓ : Level} (D : C.Base → Type ℓ)
  (select : (T : C.Base) → D T → C.Vertices T)
  {U V : C.Base} (p : U ≡ V) (v : D U)
  → subst C.Vertices p (select U v) ≡ select V (subst D p v)
selection-transport D select {U} p v = J
  (λ V p → subst C.Vertices p (select U v) ≡ select V (subst D p v))
  (substRefl {B = C.Vertices} (select U v)
    ∙ cong (select U) (sym (substRefl {B = D} v))) p

pair-stabilizer : {ℓ : Level} (D : C.Base → Type ℓ)
  (first second : (T : C.Base) → D T → C.Vertices T)
  (different : (x : D C.origin)
    → ¬ (C.vertices-at-origin .fst (first C.origin x) .fst
      ≡ C.vertices-at-origin .fst (second C.origin x) .fst))
  (x : D C.origin) (p : C.origin ≡ C.origin) → subst D p x ≡ x → p ≡ refl
pair-stabilizer D first second different x p = subst
  (λ p → subst D p x ≡ x → p ≡ refl) (secEq Read.turn-equiv p)
  (at-turn (invEq Read.turn-equiv p))
  where
  at-turn : (r : R.Rotation) → subst D (C.T.turn r) x ≡ x → C.T.turn r ≡ refl
  at-turn r fixed = cong C.T.turn (two-corners-determine-rotation r _ _ (different x)
    (sym (C.vertex-monodromy r (first C.origin x))
      ∙ cong (C.vertices-at-origin .fst)
        (selection-transport D first (C.T.turn r) x ∙ cong (first C.origin) fixed))
    (sym (C.vertex-monodromy r (second C.origin x))
      ∙ cong (C.vertices-at-origin .fst)
        (selection-transport D second (C.T.turn r) x ∙ cong (second C.origin) fixed)))
    ∙ turn-identity

first-corner : (T : C.Base) → Triangles T → C.Vertices T
first-corner T c = c .fst .fst (c .snd .fst) .fst
second-corner : (T : C.Base) → Triangles T → C.Vertices T
second-corner T c = c .fst .fst (c .fst .snd) .fst

axis-of : (i : C.Axes C.origin) (s : C.Signs C.origin i)
  → C.vertices-at-origin .fst (s .fst) .fst ≡ C.axes-at-origin .fst i
axis-of i s = cong (C.axes-at-origin .fst) (s .snd)

chamber-distinct : (c : Triangles C.origin)
  → ¬ (C.vertices-at-origin .fst (first-corner C.origin c) .fst
    ≡ C.vertices-at-origin .fst (second-corner C.origin c) .fst)
chamber-distinct c p = c .snd .snd (invEq (congEquiv C.axes-at-origin)
  (sym (axis-of (c .snd .fst) (c .fst .fst (c .snd .fst)))
    ∙ p ∙ axis-of (c .fst .snd) (c .fst .fst (c .fst .snd))))

chambers-at-origin-finite : isFinSet (Triangles C.origin)
chambers-at-origin-finite = EquivPresIsFinSet frame-equiv
  (EquivPresIsFinSet (invEquiv D.triangle-equiv) (finite-recursive 48))

finite-chamber-orbits : isFinSet (Σ C.Base Triangles)
finite-chamber-orbits = Finite.Free.finite-orbit C.origin C.base-connected loops-finite
  Triangles chambers-at-origin-finite (pair-stabilizer Triangles first-corner second-corner chamber-distinct)
