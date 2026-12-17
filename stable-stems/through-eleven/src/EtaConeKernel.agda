{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaConeKernel where

private
  module WhiteheadCone where
    -- A null outer composite on one letter of the Whitehead product
    -- makes its image factor through a contractible subjoin.  A sign
    -- from changing sphere charts can be absorbed at the source.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.GroupoidLaws using (cong-∙)
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
    open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv)
    open import Cubical.Data.Bool.Base using (Bool; true; false)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; σS; invSphere²)
    open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
    open import Cubical.HITs.Susp using (merid; suspFun)
    import Cubical.HITs.Join as J
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω→)
    open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
    open import StemSeven.JamesJoin using (chart; natural; up)
    open import SphereChartSign using (act; module On)
    open import JoinInterchange using (suspended; normalize-many)
    open import SuspendedDouble using (Null; pre; replace; cancel)
    open import TenthSuspensions using (module Nine)
    open import LowProducts using (η)
    open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
    import StemSeven.EtaPre as Pre

    private
      module C = PointedArrow (η 6)
      I₉ = fst C.quotient
      h = fst (η 5)
      loop : S₊ 8 → ptSn 9 ≡ ptSn 9
      loop x = fst (Ω→ (idfun∙ (S₊∙ 9))) (σS x)
      F = fst ([_∣_]-pre {n = 8} {m = 8} (idfun∙ (S₊∙ 9)) (idfun∙ (S₊∙ 9)))
      W = I₉ ∘ fst Nine.J.W.w
      α = J.join→ h (idfun (S₊ 8))

      abstract
        erase : {X Y : Type₀} {a : X} (p : a ≡ a) (b : Y) {f : X → Y} →
          (λ _ → b) ≡ f → cong f p ≡ refl
        erase p b = J (λ f _ → cong f p ≡ refl) refl

        letter : (x : S₊ 9) → cong I₉ (loop (h x)) ≡ refl
        letter x = cong (cong I₉) (sym (λ i → doubleCompPath-filler refl (σS (h x)) refl i) ∙ sym nat)
          ∙ cong (λ z → cong I₉ (cong (fst z) (σS x))) (Pre.With.to-normal (η 5))
          ∙ erase (σS x) (pt C.Cofiber) (sym (cong fst C.quotient-null))
          where
          nat : cong (suspFun h) (σS x) ≡ σS (h x)
          nat = cong-∙ (suspFun h) (merid x) (sym (merid (ptSn 9)))
            ∙ cong (λ z → merid (h x) ∙ sym (merid z)) (snd (η 5))

        law : (x : S₊ 9) (y : S₊ 8) →
          cong I₉ (loop y ∙ loop (h x)) ≡ cong I₉ (loop y ∙ loop (h (ptSn 9)))
        law x y = cong-∙ I₉ (loop y) (loop (h x))
          ∙ cong (cong I₉ (loop y) ∙_) (letter x ∙ sym (letter (ptSn 9)))
          ∙ sym (cong-∙ I₉ (loop y) (loop (h (ptSn 9))))

      β = J.join→ (λ (_ : S₊ 9) → h (ptSn 9)) (idfun (S₊ 8))
      vary : (z : J.join (S₊ 9) (S₊ 8)) → I₉ (F (α z)) ≡ I₉ (F (β z))
      vary (J.inl x) = refl
      vary (J.inr y) = refl
      vary (J.push x y i) j = law x y j i

      contract : (z : J.join (S₊ 9) (S₊ 8)) → β z ≡ J.inl (h (ptSn 9))
      contract (J.inl x) = refl
      contract (J.inr y) = sym (J.push (h (ptSn 9)) y)
      contract (J.push x y i) j = J.push (h (ptSn 9)) y (i ∧ ~ j)

      source = chart 8 (S₊ 9)
      target = chart 8 (S₊ 8)
      e = isoToEquiv (invIso (IsoSphereJoin 8 8))
      g = up 9 h
      invol : (b : Bool) (x : S₊ 18) → act 18 b (act 18 b x) ≡ x
      invol false x = refl
      invol true x = invSphere² 18 x

      abstract
        joined : Null (I₉ ∘ F ∘ α)
        joined = T.∣ I₉ (ptSn 9) , (λ z → vary z ∙ cong (I₉ ∘ F) (contract z)) ∣₁

        change : (b : Bool) → fst (compEquiv (invEquiv target) (invEquiv e)) ≡ act 17 b →
          Null (W ∘ g)
        change b p = replace (λ z → cong W (sym (cong g (invol b z))))
          (pre (act 18 b) (cancel source (W ∘ g ∘ act 18 b)
            (replace (λ z → cong W (sym (suspended 16 15 (up 8 h) b (fst source z))
              ∙ sym (funExt⁻ p (g (fst source z))) ∙ cong (invEq e)
                (cong (invEq target) (sym (natural 8 h z)) ∙ Cubical.Foundations.Equiv.retEq target (α z)))
              ∙ cong (I₉ ∘ F) (secEq e (α z))) joined)))

    abstract
      vanishes : Null (W ∘ fst (η 14))
      vanishes = replace (λ z → cong W (cong (λ u → fst u z) (sym (normalize-many 8 7 9 (η 5)))))
        (T.rec T.squash₁ (λ { (b , p) → change b p })
          (On.sign 15 (compEquiv (invEquiv target) (invEquiv e))))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import LowProducts using (η; η·η; ν)
open import TenthSuspensions using (A; E₉; E₁₀; module Nine)
open import SmallTorsion using (module Powers)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import StemSeven.EtaPre as Pre
import StemSeven.Signs as Signs
import MarkedNullHopf as Mark
import NullHopf as H
import TenthKernels as K

module Cone = PointedArrow (η 6)
i₉ = Cone.quotient

private
  module Seven = Chart 239 (π'Gr 15 (S₊∙ 9)) (seventh-stem 0)
  module Three = Chart 23 (π'Gr 18 (S₊∙ 16)) (third-stem 11)
  open IsGroupHom

abstract
  torsion : (x : π' 16 (S₊∙ 9)) → pos 2 ℤ[ π'Gr 15 (S₊∙ 9) ]· x ≡ 1π' 16 →
    (h : S₊∙ 18 →∙ S₊∙ 15) → ST.map (_∘∙ suspFun∙ (fst h)) x ≡ 1π' 19
  torsion x p h = cong (λ u → ST.map (_∘∙ u) x) (Pre.With.to-normal h)
    ∙ cong (fst f) (sym (snd m)) ∙ homPresℤ· f (fst m) (pos 120) ∙ vanishes (fst m)
    where
    module B = Pre.With h
    module F = B.At (S₊∙ 9)
    open F renaming (by to f)
    m : Σ[ z ∈ π' 16 (S₊∙ 9) ] pos 120 ℤ[ π'Gr 15 (S₊∙ 9) ]· z ≡ x
    m = Seven.divide 1 120 refl x p

    vanishes : (z : π' 16 (S₊∙ 9)) → pos 120 ℤ[ A 9 ]· fst f z ≡ 1π' 19
    vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      sym (homPresℤ· (π'∘∙Hom 18 u) ∣ suspMap 17 h ∣₂ (pos 120))
      ∙ cong (fst (π'∘∙Hom 18 u)) (Powers.multiple (π'Gr 18 (S₊∙ 16))
        ∣ suspMap 17 h ∣₂ 5 24 (Three.period ∣ suspMap 17 h ∣₂)) ∙ pres1 (snd (π'∘∙Hom 18 u))

open import Cubical.Homotopy.Connected
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (·-comm)
import Cubical.Data.Nat as Nat
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfLiftDesuspension using (suspend-composite-at)
import SuspendedDouble

private
  module Third = Chart 23 (π'Gr 13 (S₊∙ 11)) (third-stem 6)
  top = Pre.With.At.by (σ 4) (S₊∙ 11)
  low = Pre.With.At.by (σ 2) (S₊∙ 9)
  post = π'∘∙Hom 18 i₉
  module Z = GroupStr (snd (π'Gr 18 Cone.Cofiber))
  abstract
    connected : isConnected 3 (typ Cone.Cofiber)
    connected = isConnectedCofib 1 (isConnectedFunCancel' (fst (η 6)) (λ _ → tt) 2
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 7 (sphereConnected 9)))
      (isConnected→isConnectedFun 2 (isConnectedSubtr 2 9 (sphereConnected 10))))

    first : (x : π' 14 (S₊∙ 11)) → isInKer top x
    first x = cong (fst top) (sym (Third.generates x))
      ∙ homPresℤ· top Third.generator k
      ∙ cong (k ℤ[ A 11 ]·_) (cong (fst top) (third-stem-at-one 6) ∙ Mark.opposite)
      ∙ rUnitℤ· (A 11) k
      where
      k : Cubical.Data.Int.Base.ℤ
      k = pos (fst (invEq (fst (third-stem 6)) x))

    up : (z : π' 12 (S₊∙ 9)) → isInKer E₁₀ (fst E₉ (fst low z))
    up = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (fst E₁₀) (cong ∣_∣₂ (suspend-composite-at 11 18 u (σ 3)))
      ∙ cong ∣_∣₂ (suspend-composite-at 12 19 (suspMap 11 u) (σ 4))
      ∙ first ∣ suspMap 12 (suspMap 11 u) ∣₂

    twice : (x : fst (A 10)) → isInKer E₁₀ x → pos 2 ℤ[ A 10 ]· x ≡ 1π' 20
    twice x p = T.rec (ST.squash₂ _ _) (λ { (j , q) →
      cong (pos 2 ℤ[ A 10 ]·_) (sym q)
      ∙ sym (multiply (A 10) K.K₁₀.u 2 (fst j))
      ∙ cong (λ n → pos n ℤ[ A 10 ]· K.K₁₀.u) (·-comm 2 (fst j))
      ∙ Powers.multiple (A 10) K.K₁₀.u (fst j) 2 K.K₁₀.period }) (transport (K.K₁₀.kernel x) p)

    whitehead : isInKer post K.K₉.u
    whitehead = cong (fst post) (K.mark-nine ∙ cong (fst (π'∘∙Hom 18 Nine.J.W.w)) (sym (η·η 13)))
      ∙ SuspendedDouble.to-class (i₉ ∘∙ (Nine.J.W.w ∘∙ (η 14 ∘∙ η 15))) connected
        (SuspendedDouble.pre (fst (η 15)) WhiteheadCone.vanishes)

abstract
  kernel : (x : fst (A 9)) → isInKer E₉ x → isInKer post x
  kernel x p = T.rec (ST.squash₂ _ _) (λ { (j , q) → cong (fst post) (sym q)
    ∙ homPresℤ· post K.K₉.u (pos (fst j))
    ∙ cong (pos (fst j) ℤ[ π'Gr 18 Cone.Cofiber ]·_) whitehead
    ∙ rUnitℤ· (π'Gr 18 Cone.Cofiber) (pos (fst j)) }) (transport (K.K₉.kernel x) p)

  even : (y : S₊∙ 12 →∙ S₊∙ 9) → Signs.At.Half (π'Gr 11 (S₊∙ 9)) ∣ y ∣₂ →
    ∣ i₉ ∘∙ (y ∘∙ σ 3) ∣₂ ≡ 1π' 19
  even y (z , p) = kernel (fst low ∣ y ∣₂)
    (cong (fst E₉) (cong (fst low) (sym p) ∙ homPresℤ· low z (pos 2))
      ∙ homPresℤ· E₉ (fst low z) (pos 2) ∙ twice _ (up z))
