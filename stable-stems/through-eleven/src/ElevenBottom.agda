{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenBottom where

private
  module ThirdStageKernel where
    -- A relative retraction as in JamesConeExtension, now at the apex
    -- basepoint. It transfers kernel estimates in any degree.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEquiv)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊; sphereConnected)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
    open import Cubical.Algebra.Group.Morphisms using (isInKer)
    open import HopfKernel.AttachmentKernel using (post-injective)
    open import StemSeven.JamesDimension using
      (module Stage; Dimension; dim-stage₂; dim-seam₃; dim-sphere; section-connectivity)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    import StemSeven.JamesBoundary as B
    import StemSeven.JamesReading as J
    import StemSeven.JamesFiniteNull as N
    import StemSeven.JamesFinite as F
    import StemSeven.JamesCover as E
    import FibreExtension

    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import ThirdConeKernel using (incl; i; kernel)

    private
      open Dim using (weaken)

      product : Dimension 12 (S₊ 4 × Stage.𝕁 2)
      product R c = T.map (λ f z → f (fst z) (snd z))
        (dim-sphere (λ x → (y : Stage.𝕁 2) → R (x , y))
          (λ x → section-connectivity 8 dim-stage₂ 5 (λ y → R (x , y)) (λ y → c (x , y))))

      abstract
        dim-three : Dimension 12 (typ F.three)
        dim-three = Dim.along-equiv (invEquiv (Stage.𝕁ₙ₊₂≃Pushout 1))
          (Dim.pushout 11 _ _ (weaken (weaken (weaken dim-seam₃))) product
            (weaken (weaken (weaken (weaken dim-stage₂)))))

        dim-two : Dimension 11 (typ J.stage)
        dim-two = Dim.along-equiv (invEquiv B.Two.C≃J₂)
          (weaken (weaken (weaken dim-stage₂)))

        connected : isConnected 2 (typ F.three)
        connected = connectedFunPresConnected 2
          (isConnectedSubtr 2 3 (isConnectedPath 5 (sphereConnected 5) _ _))
          (isConnectedFunSubtr 2 14 _ F.read-three-connected)

        stage : isConnectedFun 12 (fst N.include)
        stage = isConnectedComp _ _ 12 (Stage.isConnectedIncl 4 (sphereConnected 4) 2)
          (isEquiv→isConnected _ (snd B.Two.C≃J₂) 12)

      module Extend = FibreExtension.Across.At 12 (fst N.include) stage (pt F.three)
        connected (fst E.pointed-cover) E.pointed-cover-connected (fst incl)
        (P.inl tt) (λ s → sym (P.push s))

      based : {X Y : Pointed₀} (f : X →∙ Y) (y : typ Y) →
        (fst f ≡ (λ _ → y)) → f ≡ const∙ X Y
      based {X} {Y} (g , p) y h = J (λ u _ → (q : u (pt X) ≡ pt Y) → (u , q) ≡ const∙ X Y)
        (λ q i → (λ _ → q i) , λ j → q (i ∨ j)) (sym h) p

    abstract
      descend : (n : ℕ) (x : π' (suc n) J.stage) → isInKer (π'∘∙Hom n N.include) x →
        isInKer (π'∘∙Hom n incl) x
      descend n = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ u z →
        T.rec2 (ST.squash₂ _ _) (λ { (r , e) h → cong ST.∣_∣₂
          (based (incl ∘∙ u) (r (pt F.three)) (funExt λ s →
            sym (e (fst u s)) ∙ cong r (λ j → fst (h j) s))) })
          (Extend.extend refl dim-two dim-three) (Iso.fun ST.PathIdTrunc₀Iso z)

      two : (x : π' 15 J.stage) → isInKer (π'∘∙Hom 14 N.include) x →
        pos 2 ℤ[ π'Gr 14 J.stage ]· x ≡ 1π' 15
      two x z = kernel x (descend 14 x z)

private
  module FourthTorsion where
    -- The kernel of π₁₅(J₃ S⁴) → π₁₅(ΩS⁵) has no torsion.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEquiv)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊; sphereConnected)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom; π'Gr)
    open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.JamesDimension using
      (module Stage; Dimension; dim-stage₂; dim-seam₃; dim-sphere; section-connectivity)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    import StemSeven.JamesFinite as F
    import WordSixteen
    import SphereSixteen
    import TorsionExcision

    private
      open Dim using (weaken)

      product : Dimension 12 (S₊ 4 × Stage.𝕁 2)
      product R c = T.map (λ f z → f (fst z) (snd z))
        (dim-sphere (λ x → (y : Stage.𝕁 2) → R (x , y))
          (λ x → section-connectivity 8 dim-stage₂ 5 (λ y → R (x , y)) (λ y → c (x , y))))

      abstract
        dim-three : Dimension 12 (typ F.three)
        dim-three = Dim.along-equiv (invEquiv (Stage.𝕁ₙ₊₂≃Pushout 1))
          (Dim.pushout 11 _ _ (weaken (weaken (weaken dim-seam₃))) product
            (weaken (weaken (weaken (weaken dim-stage₂)))))

        connected : isConnected 3 (typ F.three)
        connected = connectedFunPresConnected 3
          (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _))
          (isConnectedFunSubtr 3 13 _ F.read-three-connected)

      module E = TorsionExcision.Attachment 14 2 15 refl connected F.read-three F.read-three-connected
      module Q = WordSixteen.Quotient (fst F.read-three) F.read-three-connected dim-three

      module With (h : Q.Null) where
        module V = Q.With h
        B = π'Gr 15 E.Y

        abstract
          test : (k : ℕ) (y : fst B) →
            isInIm (π'∘∙Hom 15 E.j) (pos (suc k) ℤ[ B ]· y) → y ≡ 1π' 16
          test k y im = V.detect y (SphereSixteen.On.free 15 k (fst V.read y)
            (sym (homPresℤ· V.read y (pos (suc k))) ∙ T.rec (ST.squash₂ _ _) (λ { (v , t) →
               cong (fst V.read) (sym t) ∙ V.bottom E.j refl v }) im))

    abstract
      reflect : (k : ℕ) (x : π' 15 F.three) →
        pos (suc k) ℤ[ π'Gr 14 F.three ]· x ≡ 1π' 15 →
        isInKer (π'∘∙Hom 14 F.read-three) x → x ≡ 1π' 15
      reflect k x e z = T.rec (ST.squash₂ _ _)
        (λ h → E.reflect (suc k) (With.test h k) x e z) Q.exists

-- A nonzero class of order three survives from S³, through both
-- finite James stages, to π₁₆(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (Reflects; send)
import RimFifteen as Axis
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (two)
open import SevenFibreHopf using (module Adj)
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
import ElevenThreeLow as Low
import RimThree as R
private module Third = ThirdStageKernel
private module Fourth = FourthTorsion

H = π'Gr 14 J.stage
module U = Adj (S₊∙ 4) 14
read = compGroupHom (π'∘∙Hom 14 J.read-word) U.up

private
  open IsGroupHom
  enter = π'∘∙Hom 14 N.include
  word = π'∘∙Hom 14 J.read-word
  last = π'∘∙Hom 14 F.read-three

  abstract
    agrees : (x : fst H) → fst word x ≡ fst last (fst enter x)
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (cong (_∘∙ u) (sym N.read-agrees) ∙ ∘∙-assoc F.read-three N.include u)

    axis : (x : fst Axis.G) → fst word (fst Axis.enter x) ≡
      fst (π'∘∙Hom 14 J.M.read) (fst (J.M.Q.A→B 14) x)
    axis = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)

abstract
  double : (x : fst R.D) → fst read (fst R.lift x) ≡ fst (iterate 13 2 2) x
  double x = cong (fst U.up) (axis (fst R.E₃ x)) ∙ J.M.InDegree.realize-bottom 14 (fst R.E₃ x)

  detect : (r : ℕ) → Reflects (suc (2 · r)) read
  detect r x p z = sym (snd (two r) H x p)
    ∙ cong (pos (suc r) ℤ[ H ]·_) (Third.two x (Fourth.reflect (2 · r) (fst enter x)
      (send enter x p)
      (sym (agrees x) ∙ isoFunInjective (fst U.adj) _ _ (z ∙ sym (pres1 (snd U.up))))))
    ∙ rUnitℤ· H (pos (suc r))

  double-reflect : (r : ℕ) → Reflects (suc (2 · r)) (iterate 13 2 2)
  double-reflect r x p z = R.Odd.Detect.reflect r x p
    (detect r _ (send R.lift x p) (double x ∙ z))

  has-order-three : T.∥ Σ[ x ∈ fst H ] ((pos 3 ℤ[ H ]· x ≡ 1π' 15) × (¬ (fst read x ≡ 1π' 16))) ∥₁
  has-order-three = T.map (λ { (v , t , live) →
    let x = fst R.lift v
        p = sym (homPresℤ· R.lift v (pos 3)) ∙ cong (fst R.lift) t ∙ pres1 (snd R.lift)
    in x , p , λ z → live (R.Three.Detect.reflect v t (detect 1 x p z)) }) Low.order-three

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.Pushout as P
import CubicJamesMap as W
import ElevenCubic as C

private
  module V = Adj (S₊∙ 12) 14
  evaluate = π'∘∙Hom 14 W.cubic

  based : {X Y : Pointed₀} (f : X →∙ Y) (y : typ Y) →
    (fst f ≡ (λ _ → y)) → f ≡ const∙ X Y
  based {X} {Y} (g , p) y h = J (λ u _ → (q : u (pt X) ≡ pt Y) → (u , q) ≡ const∙ X Y)
    (λ q i → (λ _ → q i) , λ j → q (i ∨ j)) (sym h) p

  abstract
    vanishes : (x : fst H) → isInKer evaluate (fst word x)
    vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      T.rec (ST.squash₂ _ _) (λ { (r , a , p , q) →
        cong ST.∣_∣₂ (based (W.cubic ∘∙ (J.read-word ∘∙ u)) (r north)
          (cong (λ f → fst W.cubic ∘ fst f ∘ fst u) (sym N.read-agrees)
            ∙ cong (λ g → g ∘ P.inr ∘ fst u) p)) }) W.top

abstract
  bottom-killed : (x : fst H) → isInKer C.H (fst C.bottom x)
  bottom-killed x = cong (fst V.up)
    (cong (fst evaluate) (Iso.ret (fst U.adj) (fst word x)) ∙ vanishes x)
    ∙ pres1 (snd V.up)

  kernel-three : T.∥ Σ[ x ∈ fst C.A ] ((pos 3 ℤ[ C.A ]· x ≡ 1π' 16)
    × (¬ (x ≡ 1π' 16)) × isInKer C.H x) ∥₁
  kernel-three = T.map (λ { (x , p , z) → fst C.bottom x ,
    (sym (homPresℤ· C.bottom x (pos 3)) ∙ cong (fst C.bottom) p ∙ pres1 (snd C.bottom)) ,
    z , bottom-killed x }) has-order-three
