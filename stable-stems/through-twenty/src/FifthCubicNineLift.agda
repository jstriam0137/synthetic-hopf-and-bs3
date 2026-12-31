{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthCubicNineLift where

-- A plane in π₂₁(S⁴)[3] forces both the left projection of the
-- product model and the boundary of the cubic James map to detect
-- their three-torsion. Consequently an element of order dividing
-- nine in π₂₃(S⁵) lifts to the two-letter stage with order at most 81.

open import Cubical.Data.Nat using (snotz)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period; Reflects)
open import SaturatedKernel using (Hits)
import TernaryLine

private module TernaryPlaneConstraint where
  -- A ternary plane covered by two lines forces both lines to survive.
  -- The covering map on the right need only hit the values of f.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Fin.Properties using (pigeonhole)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.FiniteFamilyBound using (finite-choice)
  open IsGroupHom

  C = ℤGroup/ 3
  Line : {A : Group₀} → Comm A → Group₀
  Line {A} a = Torsion.group A a 3

  module Test {A B : Group₀} (a : Comm A) (f : GroupHom A B)
    (e : GroupEquiv C (Line {A} a)) where
    private
      module A = GroupStr (snd A)
      module V = Torsion A a 3 using (group; scale)
      module Z = Chart 2 V.group e using (detect; generator)
      module R = TernaryLine.At.Read A a f e using (kills; reflects)
      t = Z.generator

    abstract
      enough : ¬ ((x : fst A) → Period 3 A x → isInKer f x) → Reflects 3 f
      enough nz = R.reflects (fst t) (snd t) λ k → nz (R.kills (fst t) (snd t)
        (λ p → snotz (Z.detect 1 (GroupStr.·IdR (snd V.group) t ∙ kerGroup≡ V.scale p))) k)

  module At {U W X Z : Group₀} (u : Comm U) (w : Comm W) (x : Comm X)
    (p : GroupHom U W) (f : GroupHom W Z) (g : GroupHom X Z)
    (left-line : GroupEquiv C (Line {U} u)) (right-line : GroupEquiv C (Line {X} x))
    (plane : Hits 9 3 (idGroupHom {G = W}))
    (exact : (y : fst W) → Period 3 W y → isInKer f y →
      T.∥ Σ[ t ∈ fst (Line {U} u) ] fst p (fst t) ≡ y ∥₁)
    (cover : (y : fst W) → Period 3 W y →
      T.∥ Σ[ t ∈ fst (Line {X} x) ] fst g (fst t) ≡ fst f y ∥₁) where
    private
      module A = GroupStr (snd W)
      module B = GroupStr (snd Z)
      module D = GroupStr (snd (Line {W} w))
      module F = Torsion W w 3 using (group)
      module H = Hits plane using (distinct; elem; small)
      h : Fin 9 → fst F.group
      h i = H.elem i , H.small i

      abstract
        crowd : {G : Group₀} (e : GroupEquiv C G) →
          (¬ (Σ[ v ∈ (Fin 9 → fst G) ] ((i j : Fin 9) → v i ≡ v j → i ≡ j)))
        crowd e (v , m) = let i , j , ne , t = pigeonhole {m = 3} {n = 9} (5 , refl) (invEq (fst e) ∘ v)
          in ne (m i j (sym (secEq (fst e) _) ∙ cong (fst (fst e)) t ∙ secEq (fst e) _))

        use-right : ¬ ((z : fst X) → Period 3 X z → isInKer g z)
        use-right zero = T.rec Empty.isProp⊥ (λ v → crowd left-line
          ((fst ∘ v) , λ i j r → H.distinct (sym (snd (v i)) ∙ cong (fst p ∘ fst) r ∙ snd (v j))))
          (finite-choice {l = 9} λ i → T.rec T.squash₁ (λ { (t , q) → exact (H.elem i) (H.small i)
            (sym q ∙ zero (fst t) (snd t)) }) (cover (H.elem i) (H.small i)))

        use-left : ¬ ((z : fst U) → Period 3 U z → isInKer p z)
        use-left zero = T.rec Empty.isProp⊥ (λ v → crowd right-line
          ((fst ∘ v) , λ i j r → H.distinct (separates i j
            (sym (snd (v i)) ∙ cong (fst g ∘ fst) r ∙ snd (v j)))))
          (finite-choice {l = 9} λ i → cover (H.elem i) (H.small i))
          where
          separates : (i j : Fin 9) → fst f (H.elem i) ≡ fst f (H.elem j) → H.elem i ≡ H.elem j
          separates i j r = T.rec (A.is-set _ _) (λ { (t , a) → sym (A.·IdR _) ∙ cong (H.elem i A.·_)
            (sym (A.·InvL _)) ∙ A.·Assoc _ _ _ ∙ cong (A._· H.elem j)
              (sym a ∙ zero (fst t) (snd t)) ∙ A.·IdL _ })
            (exact (fst y) (snd y) (pres· (snd f) _ _
              ∙ cong₂ B._·_ r (presinv (snd f) _) ∙ B.·InvR _))
            where
            y : fst F.group
            y = h i D.· D.inv (h j)

    abstract
      left : Reflects 3 p
      left = Test.enough u p left-line use-left

      right : Reflects 3 g
      right = Test.enough x g right-line use-right

open import Cubical.Foundations.Prelude hiding (J; lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.MorphismProperties using
  (idGroupHom; invGroupIso; GroupIso→GroupEquiv; compGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesReading using (module M)
open import RelativeMultiple using (Killed)
open import ChosenCharts using (C)
open import PrimaryHeight using (cancel)
open import MultipleLift using (Divides)
open import SevenFibreHopf using (module Adj)
open import FifthCubicInvariant using (James; Agreement)
open import FifthCubicFibre using (Over)
open import FifthCubicBridge using (module On)
open import RimAxisConstraint using (J; W; i; module T₇)
open import RimProductAxes using (U)
import TorsionLifts

open IsGroupHom

X = π'Gr 21 (Ω (S₊∙ 13))
D = π'Gr 22 (Ω (S₊∙ 13))
K = π'Gr 21 M.stage
H = π'Gr 22 (S₊∙ 5)
Z = π'Gr 21 (S₊∙ 5)
module L = M.InDegree 20
private
  module V = M.InDegree 21
  module Y = Adj (S₊∙ 12)
c = π'-comm 20 {A = Ω (S₊∙ 13)}

module Given (e : GroupEquiv (C 6) (π'Gr 22 (S₊∙ 13)))
  (e' : GroupEquiv (C 504) (π'Gr 23 (S₊∙ 13))) (bottom : Killed 4 Z)
  (line : GroupEquiv (C 3) T₇.group) (plane : Hits 9 3 (idGroupHom {G = W}))
  (p : GroupHom U W)
  (exact : {B : Group₀} (f : GroupHom J B) → Divides 3 f → (x : fst W) → Period 3 W x →
    isInKer (compGroupHom i f) x → T.∥ Σ[ u ∈ fst T₇.group ] fst p (fst u) ≡ x ∥₁)
  (h : James) (a : Agreement h) (s : Over h) (t : On.Base h a s) where
  module B = On.By h a s t

  module Q = B.Q
  private
    E = compGroupEquiv e (GroupIso→GroupEquiv (invGroupIso (Y.adj 21)))
    E' = compGroupEquiv e' (GroupIso→GroupEquiv (invGroupIso (Y.adj 22)))
    module R = TernaryLine.At.From X c 5 2 refl E using (chart; t; three)
    module A = Chart 5 X E
    module P = Torsion X c 3 using (group)
    d = B.F.B→fib 20
    f = compGroupHom i (Q.A→B 20)
    j = Q.A→B 21
    r = B.F.fib→A 21
    g = B.F.A→B 21
    module B₀ = GroupStr (snd (π'Gr 20 B.F.fib))
    module X₀ = GroupStr (snd X)
    small = Chart.period 503 D E'
    module Raise = TorsionLifts.Bound (B.F.B→fib 21) r (B.F.Ker-fib→A⊂Im-B→fib 21)
      9 9 56 (inverse 9 56 5 31 refl) small using (raise)

    abstract
      axis : GroupEquiv (C 3) P.group
      axis = R.chart R.t R.three (λ q → snotz (A.detect 2 q))

      zero : (x : fst W) → Period 3 W x → isInKer (B.F.fib→A 20) (fst f x)
      zero x per = B.same 20 _ ∙ isoFunInjective (fst L.adj) _ (1π' 21)
        (cancel {Z} 3 4 (inverse 3 4 1 1 refl) _ (send {n = 3} L.realize _ (send {n = 3} i x per))
          (bottom _) ∙ sym (pres1 (snd L.adj)))

      cover : (x : fst W) → Period 3 W x →
        T.∥ Σ[ z ∈ fst P.group ] fst d (fst z) ≡ fst f x ∥₁
      cover x per = T.map (λ { (v , q) → (pos 4 ℤ[ X ]· v ,
          sym (multiply X v 3 4) ∙ multiply X v 2 6
          ∙ cong (pos 2 ℤ[ X ]·_) (A.period v) ∙ pres1 (snd (Torsion.scale X c 2))) ,
        homPresℤ· d v (pos 4) ∙ cong (pos 4 ℤ[ π'Gr 20 B.F.fib ]·_) q
          ∙ cong (fst f x B₀.·_) (send {n = 3} f x per) ∙ B₀.·IdR _ })
        (B.F.Ker-fib→A⊂Im-B→fib 20 _ (zero x per))

    module Proof = TernaryPlaneConstraint.At (π'-comm 19 {A = S₊∙ 7}) (π'-comm 19 {A = S₊∙ 4})
      c p f d line axis plane (exact _ (B.J.divides-top 17 1 refl)) cover using (left; right)

    abstract
      first : (x : fst H) → Period 9 H x → TorsionLifts.Lift 81 r (Iso.inv (fst V.adj) x)
      first x per = Raise.raise y b (B.F.Ker-A→B⊂Im-fib→A 21 y (Proof.right (fst g y)
        (cancel {X} 3 2 (inverse 3 2 2 1 refl) _
          (sym (multiply X (fst g y) 3 3) ∙ send {n = 9} g y b)
          (sym (multiply X (fst g y) 2 3) ∙ A.period _))
        (B.F.Im-A→B⊂Ker-B→fib 20 _ T.∣ y , refl ∣₁)))
        where
        y : fst (π'Gr 21 (Ω (S₊∙ 5)))
        y = Iso.inv (fst V.adj) x
        b : Period 9 (π'Gr 21 (Ω (S₊∙ 5))) y
        b = send {n = 9} (Cubical.Algebra.Group.MorphismProperties.GroupIso→GroupHom
          (invGroupIso V.adj)) x per

  abstract
    detects : Reflects 3 p
    detects = Proof.left

    lift : (x : fst H) → Period 9 H x → TorsionLifts.Lift 81 V.realize x
    lift x per = T.rec T.squash₁ (λ { (w , order , q) → T.map
      (λ { (y , b , u) → y , b , cong (Iso.fun (fst V.adj))
        (sym (B.same 21 y) ∙ cong (fst r) u ∙ q) ∙ Iso.sec (fst V.adj) x })
      (TorsionLifts.lift j 81 (TorsionLifts.combine j 9 9 sq sq) w order) }) (first x per)
      where
      sq : Divides 9 j
      sq = TorsionLifts.nine j (B.J.divides-top 18 0 refl)
