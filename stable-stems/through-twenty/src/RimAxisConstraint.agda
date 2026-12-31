{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RimAxisConstraint where

-- The older divisible kernel at π₂₀(R) forces injectivity after
-- comparison on the current three-torsion. Projection of π₂₁(R)
-- into S⁴ then leaves only the first of the two product axes.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesReading using (module M)
open import ThreeByThree using (send; Period; Reflects)
open import RelativeMultiple using (Killed)
open import PrimaryHeight using (cancel; powers)
open import PrimeTransfer using (Reduced)
open import SaturatedKernel using (DividesKernel)
open import MultipleLift using (Divides)
open import RimProductRealization using (Model; Comparison)
open import RimProductAxes using (U; V; E; split; α; β)
import RimLocalizedAxes
import TorsionLifts
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun)
open IsGroupHom

F = M.Q.fib
J = π'Gr 20 M.stage
W = π'Gr 20 (S₊∙ 4)
G = π'Gr 20 F
R = π'Gr 19 F
p = M.Q.fib→A 20
p₀ = M.Q.fib→A 19
i = M.Q.A→B 20
d = M.Q.B→fib 19
module T₇ = Torsion U (π'-comm 19 {A = S₊∙ 7}) 3
module X = GroupStr (snd G)
module Y = GroupStr (snd W)

module At (c : isConnected 8 (typ F)) (j : Model →∙ F) (cj : isConnectedFun 4 (fst j))
  (test : Comparison j) (previous : Killed 6 RimLocalizedAxes.D)
  (divide : DividesKernel 3 p₀) (onto : isSurjective E)
  (upper : Killed 24 U) (bound : Killed 24 W) where
  module A = RimLocalizedAxes.Given c j cj test
  open A public using (map; first; second)
  left = compGroupHom first p
  right = compGroupHom second p
  private
    module L = GroupStr (snd R)
    module N = GroupStr (snd J)

  abstract
    reflect : {B : Group₀} (f : GroupHom J B) → Divides 3 f → Reflects 3 f
    reflect f sq x a e = T.rec (N.is-set _ _) (λ { (v , q) →
      cancel {J} 3 8 (inverse 3 8 2 5 refl) x a (T.rec (N.is-set _ _) (λ { (y , r) →
        cong (pos 8 ℤ[ J ]·_) (sym q) ∙ sym (multiply J v 8 3)
         ∙ cong (pos 24 ℤ[ J ]·_) (sym r) ∙ send {n = 24} i y (bound y) })
      (M.Q.Ker-B→fib⊂Im-A→B 19 v (trivial (fst d v)
         (sym (homPresℤ· d v (pos 3)) ∙ cong (fst d) q ∙ three x a)
         (M.Q.Im-B→fib⊂Ker-fib→A 19 _ T.∣ v , refl ∣₁)))) })
      (TorsionLifts.kernel f 3 sq x e)
      where
      trivial : (u : fst R) → Period 3 R u → isInKer p₀ u → u ≡ L.1g
      trivial u b z = T.rec (L.is-set _ _) (λ { (w , r , _) → sym r ∙
        A.reduced-previous previous w (cong (pos 3 ℤ[ R ]·_) r ∙ b) }) (divide u z)
      three : (w : fst J) → Period 3 J w → isInKer d w
      three w a = trivial (fst d w) (send {n = 3} d w a)
        (M.Q.Im-B→fib⊂Ker-fib→A 19 _ T.∣ w , refl ∣₁)

  module Given (eight : (v : fst V) → Period 8 W (fst right v)) where
    private
      s = Torsion.scale W (π'-comm 19 {A = S₊∙ 4}) 8
      t = Torsion.scale G (π'-comm 19 {A = F}) 8
      abstract
        initial : (u : fst U) (v : fst V) → fst s (fst p (fst first u X.· fst second v))
          ≡ fst left (pos 8 ℤ[ U ]· u)
        initial u v = cong (fst s) (pres· (snd p) _ _) ∙ pres· (snd s) _ _
          ∙ cong (fst s (fst left u) Y.·_) (eight v) ∙ Y.·IdR _
          ∙ sym (homPresℤ· left u (pos 8))

    abstract
      exact : {B : Group₀} (f : GroupHom J B) → Divides 3 f → (x : fst W) → Period 3 W x →
        isInKer (compGroupHom i f) x → T.∥ Σ[ u ∈ fst T₇.group ] fst left (fst u) ≡ x ∥₁
      exact f sq x a e = T.rec T.squash₁ (λ { (z , r) → T.map
        (λ { (u , v , y , k) → finish u v y (cong (fst p) k ∙ r) }) (A.axes previous onto z) })
        (M.Q.Ker-A→B⊂Im-fib→A 20 x (reflect f sq (fst i x) (send {n = 3} i x a) e))
        where
        finish : (u : fst U) (v : fst V) (y : fst G) →
          fst p ((fst first u X.· fst second v) X.· (pos 3 ℤ[ G ]· y)) ≡ x →
          Σ[ u ∈ fst T₇.group ] fst left (fst u) ≡ x
        finish u v y k = (pos 2 ℤ[ U ]· z , powers U z 3 2 ∙ cong (pos 2 ℤ[ U ]·_) (snd h) ∙ rUnitℤ· U (pos 2)) , homPresℤ· left z (pos 2)
          ∙ cong (pos 2 ℤ[ W ]·_) (sym (initial u v) ∙ sym (Y.·IdR _)
            ∙ cong (fst s (fst p (fst first u X.· fst second v)) Y.·_)
              (sym (cong (fst s) (homPresℤ· p y (pos 3)) ∙ sym (multiply W (fst p y) 8 3)
                ∙ bound (fst p y)))
            ∙ sym (pres· (snd s) _ _) ∙ cong (fst s) (sym (pres· (snd p) _ _) ∙ k))
          ∙ snd (inverse 3 8 2 5 refl) W x a
          where
          z : fst U
          z = pos 8 ℤ[ U ]· u
          h : fst T₇.group
          h = z , sym (multiply U u 3 8) ∙ upper u

      generate : Reflects 3 left → (z : fst G) → Period 81 G z → isInKer p z → isInIm second z
      generate read z order k = T.rec T.squash₁ (λ { (w , _ , r) → T.map
        (λ { (u , v , q) → finish u v (sym (pres· (snd map) _ _) ∙ cong (fst map) q ∙ r) })
        (split onto w) }) (TorsionLifts.lift map 81 (TorsionLifts.combine map 9 9 sq sq) z order)
        where
        sq : Divides 9 map
        sq = TorsionLifts.nine map A.comparison

        finish : (u : fst U) (v : fst V) → fst first u X.· fst second v ≡ z →
          Σ[ w ∈ fst V ] fst second w ≡ z
        finish u v q = pos 71 ℤ[ V ]· (pos 8 ℤ[ V ]· v) , homPresℤ· second _ (pos 71)
          ∙ cong (pos 71 ℤ[ G ]·_) (homPresℤ· second _ (pos 8)
            ∙ sym (X.·IdL _) ∙ cong (X._· fst t (fst second v)) (sym (sym (homPresℤ· first u (pos 8))
              ∙ cong (fst first) (read _ (sym (multiply U u 3 8) ∙ upper u)
                (sym (initial u v) ∙ cong (fst s) (cong (fst p) q ∙ k) ∙ pres1 (snd s)))
              ∙ pres1 (snd first)))
            ∙ sym (pres· (snd t) _ _) ∙ cong (fst t) q)
          ∙ snd (inverse 81 8 71 7 refl) G z order
