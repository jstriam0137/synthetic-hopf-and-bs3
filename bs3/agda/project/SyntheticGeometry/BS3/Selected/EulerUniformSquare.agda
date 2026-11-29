{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.EulerUniformSquare where

-- The selected carrier transverse Euler sweep with an arbitrary final
-- axis, as required by the original selected/sweep.patch.  Literal sign
-- transport and all four native longitude edges are kept.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations
import SyntheticGeometry.BS3.Selected.JoinAssociatorNaturality as Assoc
import SyntheticGeometry.BS3.Selected.EquivalencePathReadback as Reading
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges
import SyntheticGeometry.BS3.Selected.JoinSuspensionCoordinate as Coordinate
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Panel
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Selected
import SyntheticGeometry.BS3.Selected.ProjectivePoles as Poles

module Actual = Rotations.Construction two-point-origin using (flip; Xsweep; module A)

arc : {A : Type₀} → A → J.inl true ≡ J.inl {B = A} false
arc q = J.push true q ∙ sym (J.push false q)

arc-flip : {A B : Type₀} (u : A → B) (q : A)
  → cong (J.join→ not u) (arc q) ≡ sym (arc (u q))
arc-flip u q = congFunct (J.join→ not u) (J.push true q) (sym (J.push false q))
  ∙ sym (symDistr (J.push true (u q)) (sym (J.push false (u q))))

module Transverse (B : Type₀) where
  Q = J.join Bool B
  Y = J.join Bool Q
  X : (Bool → Bool) → Y → Y
  X f = J.join→ f (J.join→ f (λ b → b))
  module N = Assoc.Maps Actual.flip Actual.flip (λ (b : B) → b) using (back; natural)
  equivalence : J.join (J.join Bool Bool) B ≃ Y
  equivalence = J.joinAssocDirect

  sweep : (x : Y) → X Actual.flip x ≡ x
  sweep = Selected.Motion.sweep Bool Actual.flip (Actual.A.sweep false) B

  sign : Actual.flip ≡ not
  sign = funExt (Two.flip-bool (two-point-origin .snd))
  move : (x : Y) → X not x ≡ x
  move x = cong (λ f → X f x) (sym sign) ∙ sweep x

  via : (f : Bool → Bool) (i : Bool) → X f (J.inl i) ≡ J.inl i
  via f i = J.push (f i) (J.inl i) ∙ sym (J.push i (J.inl i))

  private
    back-via : (f : Bool → Bool) (i : Bool)
      → cong (invEq equivalence) (via f i)
        ≡ cong J.inl (J.push (f i) i ∙ sym (J.push i i))
    back-via f i = congFunct (invEq equivalence)
        (J.push (f i) (J.inl i)) (sym (J.push i (J.inl i)))
      ∙ sym (congFunct J.inl (J.push (f i) i) (sym (J.push i i)))

  selected-pole : (i : Bool) → sweep (J.inl i) ≡ via Actual.flip i
  selected-pole i = Poles.Motion.left Bool Actual.flip (Actual.A.sweep false) B i i refl

  moved-pole : (i : Bool) → move (J.inl i) ≡ via not i
  moved-pole i = cong (cong (λ f → X f (J.inl i)) (sym sign) ∙_) (selected-pole i)
    ∙ Square→compPath (λ k j → via (sign (~ k)) i j)
    ∙ sym (rUnit (via not i))

  at-north : sym (move (J.inl true)) ≡ arc (J.inl true)
  at-north = cong sym (moved-pole true)
    ∙ symDistr (J.push false (J.inl true)) (sym (J.push true (J.inl true)))
  at-south : sym (move (J.inl false)) ≡ sym (arc (J.inl false))
  at-south = cong sym (moved-pole false)

  mirror : Q → Q
  mirror = J.join→ not (λ b → b)

  raw : (q : Q) → R.Oriented (sym (move (J.inl true))) (move (J.inl false))
    (arc q) (sym (cong (X not) (arc q)))
  raw q i j = move (arc q j) (~ i)

  native : (q : Q) → R.Oriented (arc (J.inl true)) (arc (J.inl false))
    (arc q) (arc (mirror q))
  native q = Edges.change at-north (moved-pole false) refl
    (cong sym (arc-flip mirror q)) (raw q)

actual-sweep : (z : J.join Bool (J.join Bool Bool)) → Transverse.sweep Bool z ≡ Actual.Xsweep z
actual-sweep z = refl

module Longitude (A B : Type₀) (e : A ≃ B) where
  module Native = Transverse B using (Q; Y; mirror; native)
  read : Native.Q → S.Susp A
  read = S.suspFun (invEq e) ∘ Coordinate.Coordinate.collapse B
  read-equivalence : Native.Q ≃ S.Susp A
  read-equivalence = compEquiv (Coordinate.Coordinate.equivalence B)
    (S.congSuspEquiv (invEquiv e))
  read2 : Native.Y → S.Susp (S.Susp A)
  read2 = S.suspFun read ∘ Coordinate.Coordinate.collapse Native.Q

  edge : (q : Native.Q) → cong read2 (arc q) ≡ S.merid (read q)
  edge q = congFunct read2 (J.push true q) (sym (J.push false q))
    ∙ sym (rUnit (S.merid (read q)))

  input : S.Susp A → Native.Q
  input = invEq read-equivalence
  input-read : (s : S.Susp A) → read (input s) ≡ s
  input-read = secEq read-equivalence

  reflected : (q : Native.Q) → read (Native.mirror q) ≡ S.invSusp (read q)
  reflected q = cong (S.suspFun (invEq e)) (Coordinate.Coordinate.flip B q)
    ∙ Coordinate.inversion-natural (invEq e) (Coordinate.Coordinate.collapse B q)

  at-input : (s : S.Susp A) (q : Native.Q) → read q ≡ s → Panel.SquareAt s
  at-input s q cal = Edges.mapped read2 (edge (J.inl true)) (edge (J.inl false))
    (edge q ∙ cong S.merid cal)
    (edge (Native.mirror q) ∙ cong S.merid (reflected q ∙ cong S.invSusp cal)) (Native.native q)

  longitude : (s : S.Susp A) → Panel.SquareAt s
  longitude s = at-input s (input s) (input-read s)

  input-independent : (s : S.Susp A) (q r : Native.Q)
    (cq : read q ≡ s) (cr : read r ≡ s) → at-input s q cq ≡ at-input s r cr
  input-independent s q r cq cr = cong (λ v → at-input s (v .fst) (v .snd))
    (isContr→isProp (read-equivalence .snd .equiv-proof s) (q , cq) (r , cr))
