{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenSquareEta where

-- A null composite fη gives a three-cell complex. In dimensions
-- 10,20,22 it retains the integral Hopf invariant of f and has a
-- nonzero Sq² on the reduction of its integral middle class.
open import Cubical.Foundations.Prelude hiding (lift; Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
open import Cubical.Foundations.HLevels using (isOfHLevelPlus; isOfHLevelPath')
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Int.Base using (ℤ; pos; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; sphereElim)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (inrConnected; isConnected→isConnectedFun; module elim)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.HopfInvariant.Base using
  (HopfInvariant; Hopfα; Hopfβ; Hopfα-Iso; Hopfα-Iso-α; Hopfβ-Iso; Hopfβ↦1)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd; coHom)
open import Cubical.ZCohomology.GroupStructure using (coHomGr; coHomFun; coHomMorph)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using
  (module PointedArrow; cofiber-extension∙; connecting∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
import StemSeven.EtaPre as Pre
import StemSeven.CupIteration as ModTwo
import FourCell

-- Retain a pointed lift and its projection, starting only from equality
-- of homotopy classes. This works for arbitrary spherical attachments.
module Coextension {m n : ℕ} {Y : Pointed₀} (f : S₊∙ (suc n) →∙ Y)
  (a : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  C = cofib∙ (fst f)
  q = connecting∙ (fst f)
  Lift = Σ[ v ∈ (S₊∙ (suc (suc m)) →∙ C) ] q ∘∙ v ≡ suspMap m a

  module Fill (h : f ∘∙ a ≡ const∙ _ _) where
    private
      cap : (x : S₊ (suc m)) → Path (typ C) (inl tt) (inr (pt Y))
      cap x = push (fst a x) ∙ cong inr (cong (λ u → fst u x) h)

    lift : S₊∙ (suc (suc m)) →∙ C
    fst lift north = inl tt
    fst lift south = inr (pt Y)
    fst lift (merid x i) = cap x i
    snd lift = refl

    private
      reads : (x : S₊ (suc m)) → cong (fst q) (cap x) ≡ merid (fst a x)
      reads x = cong-∙ (fst q) (push (fst a x)) (cong inr (cong (λ u → fst u x) h))
        ∙ sym (rUnit _)

      straight : q ∘∙ lift ≡ Pre.With.straight a
      fst (straight k) north = north
      fst (straight k) south = south
      fst (straight k) (merid x i) = reads x k i
      snd (straight k) = sym (rUnit refl) k

    projection : q ∘∙ lift ≡ suspMap m a
    projection = straight ∙ Pre.With.to-normal a

  abstract
    coextend : ST.∣ f ∘∙ a ∣₂ ≡ 1π' (suc m) → T.∥ Lift ∥₁
    coextend e = T.map (λ p → Fill.lift p , Fill.projection p) (Iso.fun ST.PathIdTrunc₀Iso e)

private
  H : ℕ → Pointed₀ → Type₀
  H n A = coHomRed n ℤ/2 A

red : {X : Pointed₀} → (X →∙ coHomK-ptd 20) → H 20 X
red v = ST.∣ (ModTwo.red 19 , ModTwo.point 19) ∘∙ v ∣₂

module Bottom (f : S₊∙ 19 →∙ S₊∙ 10) where
  C = cofib∙ (fst f)
  q = connecting∙ (fst f)
  α = Hopfα 8 f
  β = Hopfβ 8 f
  h = HopfInvariant 8 f

  abstract
    orientation : ST.∣ (λ z → Tr.∣ fst q z ∣ₕ) ∣₂ ≡ β
    orientation = cong ST.∣_∣₂ (funExt λ
      { (inl _) → refl
      ; (inr _) → λ j → Tr.∣ merid (ptSn 19) (~ j) ∣ₕ
      ; (push a i) → λ j → Tr.∣ compPath-filler (merid a) (sym (merid (ptSn 19))) j i ∣ₕ })

    square : α ⌣ α ≡ h ℤ[ coHomGr 20 (typ C) ]· β
    square = let e = Hopfβ-Iso 8 f
                 r = Iso.fun (fst e)
             in isoFunInjective (fst e) _ _
      (sym (cong r (cong (λ k → subst (λ n → coHom n (typ C)) k (α ⌣ α))
        (isSetℕ 20 20 _ refl) ∙ transportRefl (α ⌣ α)))
      ∙ sym (homPresℤ· (GroupIso→GroupHom e) β h
        ∙ cong (h ℤ[ ℤGroup ]·_) (Hopfβ↦1 8 f) ∙ rUnitℤ·ℤ h))

  module Top (v : S₊∙ 21 →∙ C) where
    X = cofib∙ (fst v)

    -- The inclusion of the two lower cells is 22-connected, so
    -- restriction is invertible in integral degrees 10 and 20.
    private
      inc : typ C → typ X
      inc = inr
      connected = inrConnected 22 (λ _ → tt) (fst v)
        (isConnected→isConnectedFun 22 (sphereConnected 21))

    low : Iso (coHom 10 (typ X)) (coHom 10 (typ C))
    low = ST.setTruncIso (elim.isIsoPrecompose inc 22
      (λ _ → coHomK 10 , isOfHLevelPlus 10 (Tr.isOfHLevelTrunc 12)) connected)

    middle : Iso (coHom 20 (typ X)) (coHom 20 (typ C))
    middle = ST.setTruncIso (elim.isIsoPrecompose inc 22
      (λ _ → coHomK 20 , Tr.isOfHLevelTrunc 22) connected)

    x = Iso.inv low α

    abstract
      bottom-degree : Iso.fun (fst (Hopfα-Iso 8 f)) (coHomFun 10 inc x) ≡ pos 1
      bottom-degree = cong (Iso.fun (fst (Hopfα-Iso 8 f))) (Iso.sec low α) ∙ Hopfα-Iso-α 8 f

    off-cells : (d : ℕ) → ¬ (suc (suc d) ≡ 10) → ¬ (suc d ≡ 19) → ¬ (suc d ≡ 21) →
      (u : H (suc (suc d)) X) → u ≡ 0ₕ∙ (suc (suc d))
    off-cells d a b c = FourCell.At.gap v (suc d) (Sphere.Initial.other-degree 20 d c)
      (FourCell.At.gap f (suc d) (Sphere.Initial.other-degree 18 d b)
        (Sphere.Initial.other-degree 9 (suc d) a))

    abstract
      product : (y : coHom 20 (typ X)) → coHomFun 20 inc y ≡ β →
        x ⌣ x ≡ h ℤ[ coHomGr 20 (typ X) ]· y
      product y p = isoFunInjective middle _ _
        (natural x ∙ cong (λ z → z ⌣ z) (Iso.sec low α) ∙ square
          ∙ sym (homPresℤ· (coHomMorph 20 inc) y h
            ∙ cong (h ℤ[ coHomGr 20 (typ C) ]·_) p))
        where
        natural : (z : coHom 10 (typ X)) →
          coHomFun 20 inc (z ⌣ z) ≡ coHomFun 10 inc z ⌣ coHomFun 10 inc z
        natural = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    module Over (a : S₊∙ 21 →∙ S₊∙ 20) (p : q ∘∙ v ≡ a) where
      private
        module Q = Square.At v a (idfun∙ (S₊∙ 21)) q (funExt⁻ (cong fst p)) using (map; module In)
        module L = LES.Sequence a ℤ/2 21 using (connecting; kernel-quotient-image-connecting)
        module M = LES.Sequence v ℤ/2 21 using (connecting)
        module D = Detect.At 18 20 2 (1 , refl) (18 , refl) a using (detects)
        module A = PointedArrow a using (Cofiber; quotient)

        off = Sphere.Initial.other-degree
        gap : (u : H 21 C) → u ≡ 0ₕ∙ 21
        gap = FourCell.At.gap f 20
          (off 18 19 (λ r → <→≢ (0 , refl) (sym r)))
          (off 9 20 (λ r → <→≢ (10 , refl) (sym r)))

        abstract
          top-inj : isInjective (coHomHom∙ {G = ℤ/2} 22 Q.map)
          top-inj z null = T.rec (ST.squash₂ _ _)
            (λ { (w , eq) → sym eq ∙ cong (L.connecting .fst)
              (FourCell.At.connect-inj v 21 gap w (sym (cong (M.connecting .fst)
                (Exact.Functor.identity ℤ/2 21 (S₊∙ 21) w))
              ∙ sym (Q.In.connecting-square ℤ/2 21 w)
              ∙ cong (coHomFun∙ 22 Q.map) eq ∙ null))
              ∙ IsGroupHom.pres1 (L.connecting .snd) })
            (L.kernel-quotient-image-connecting z (off 19 21 (λ r → <→≢ (1 , refl) (sym r)) _))

        cap : (s : S₊ 21) → Path (coHomK 20) Tr.∣ ptSn 20 ∣ₕ Tr.∣ fst a s ∣ₕ
        cap = sphereElim 20 (λ _ → isOfHLevelPath' 21 (Tr.isOfHLevelTrunc 22) _ _)
          (sym (cong Tr.∣_∣ₕ (snd a)))

        u : A.Cofiber →∙ coHomK-ptd 20
        u = cofiber-extension∙ (fst a) Tr.∣ ptSn 20 ∣ₕ Tr.∣_∣ₕ cap

        nonzero : ¬ (coHomFun∙ 20 A.quotient (red u) ≡ 0ₕ∙ 20)
        nonzero eq = T.rec isProp⊥ (λ r → ModTwo.nonzero 19 (funExt⁻ (cong fst r)))
          (Iso.fun ST.PathIdTrunc₀Iso eq)

      y : X →∙ coHomK-ptd 20
      y = u ∘∙ Q.map

      abstract
        restrict : coHomFun 20 inc ST.∣ fst y ∣₂ ≡ β
        restrict = orientation

        cup : x ⌣ x ≡ h ℤ[ coHomGr 20 (typ X) ]· ST.∣ fst y ∣₂
        cup = product ST.∣ fst y ∣₂ restrict

        generates : (t : coHom 20 (typ X)) → Σ[ z ∈ ℤ ]
          z ℤ[ coHomGr 20 (typ X) ]· ST.∣ fst y ∣₂ ≡ t
        generates t = let e = Hopfβ-Iso 8 f
                          r = Iso.fun (fst e)
                          z = r (coHomFun 20 inc t)
                      in z , isoFunInjective middle _ _
          (homPresℤ· (coHomMorph 20 inc) ST.∣ fst y ∣₂ z
          ∙ cong (z ℤ[ coHomGr 20 (typ C) ]·_) restrict
          ∙ isoFunInjective (fst e) _ _
            (homPresℤ· (GroupIso→GroupHom e) β z
            ∙ cong (z ℤ[ ℤGroup ]·_) (Hopfβ↦1 8 f) ∙ rUnitℤ·ℤ z))

        detects : Witness A.Cofiber 20 2 (18 , refl) →
          ¬ (SqRed⁺ 20 2 (red y) ≡ 0ₕ∙ 22)
        detects w null = D.detects w (red u) nonzero
          (top-inj (SqRed⁺ 20 2 (red u))
            (SqRed⁺-natural 20 2 Q.map (red u)
            ∙ cong (SqRed⁺ 20 2)
              (cong ST.∣_∣₂ (∘∙-assoc (ModTwo.red 19 , ModTwo.point 19) u Q.map))
            ∙ null))

-- The obstruction involves only the cohomology of a three-cell
-- complex. The sign of the integral middle generator is immaterial.
DividedSquare : Pointed₀ → Type₀
DividedSquare X =
  Σ[ x ∈ coHom 10 (typ X) ] Σ[ y ∈ (X →∙ coHomK-ptd 20) ] Σ[ z ∈ ℤ ]
    (abs z ≡ 2)
  × (x ⌣ x ≡ z ℤ[ coHomGr 20 (typ X) ]· ST.∣ fst y ∣₂)
  × ((t : coHom 20 (typ X)) → Σ[ k ∈ ℤ ]
      k ℤ[ coHomGr 20 (typ X) ]· ST.∣ fst y ∣₂ ≡ t)
  × (¬ (SqRed⁺ 20 2 (red y) ≡ 0ₕ∙ 22))

module Test (f : S₊∙ 19 →∙ S₊∙ 10) (a : S₊∙ 20 →∙ S₊∙ 19)
  (two : abs (HopfInvariant 8 f) ≡ 2)
  (sq : Witness (cofib∙ (fst (suspMap 19 a))) 20 2 (18 , refl)) where
  module B = Bottom f
  module L = Coextension f a

  Example : Type₀
  Example = Σ[ v ∈ (S₊∙ 21 →∙ B.C) ] DividedSquare (B.Top.X v)

  private
    build : L.Lift → Example
    build (v , p) = v , K.x , U.y , B.h , two , U.cup , U.generates , U.detects sq
      where
      module K = B.Top v
      module U = K.Over (suspMap 19 a) p

  abstract
    consequence : ST.∣ f ∘∙ a ∣₂ ≡ 1π' 20 → T.∥ Example ∥₁
    consequence e = T.map build (L.coextend e)

    obstruction : ¬ Example → ¬ (ST.∣ f ∘∙ a ∣₂ ≡ 1π' 20)
    obstruction no e = T.rec isProp⊥ no (consequence e)

-- The actual tenth James column. All witnesses below are supplied
-- by the specified Hopf map and the existing signed Hopf calculation.
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import HopfKernel.Brunerie using (module Critical)
import HopfKernel.WhiteheadSquare as W
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; iso; compIso)
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Nat.Order using (≤-refl; isProp≤; _≤_; ≤-sucℕ; ≤-trans)
open import Cubical.Homotopy.Hopf using (module S¹Hopf)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW
import StemSeven.TopWitness as Top

-- Induct from η₂ so this calculation only imports the Hopf bundle,
-- independently of the higher stable product calculations.
module Hopf where
  private
    open S¹Hopf using (TotalHopf→JoinS¹S¹; JoinS¹S¹→TotalHopf;
      JoinS¹S¹→TotalHopf→JoinS¹S¹; TotalHopf→JoinS¹S¹→TotalHopf)
    module Bundle = Thom.SphereFamily 0 2 (<→≢ (0 , refl)) north S¹Hopf.HopfSuspS¹
      (idEquiv (S₊ 1)) (isoToEquiv (compIso (iso TotalHopf→JoinS¹S¹ JoinS¹S¹→TotalHopf
        JoinS¹S¹→TotalHopf→JoinS¹S¹ TotalHopf→JoinS¹S¹→TotalHopf) (IsoSphereJoin 1 1)))

  eta : (k : ℕ) → S₊∙ (3 + k) →∙ S₊∙ (2 + k)
  eta 0 = HopfMap
  eta (suc k) = suspMap (2 + k) (eta k)

  bound : (k : ℕ) → 2 ≤ 2 + k
  bound 0 = ≤-refl
  bound (suc k) = ≤-trans (bound k) ≤-sucℕ

  abstract
    witness : (k : ℕ) → Witness (cofib∙ (fst (eta k))) (2 + k) 2 (bound k)
    witness 0 = Top.On.witness (cofib∙ Bundle.projection) 1 T.∣ Bundle.classes ∣₁
    witness (suc k) = subst (λ u → Witness (cofib∙ u) (3 + k) 2 (bound (suc k)))
      (cong fst (Pre.With.to-normal (eta k)))
      (SqW.suspend-attachment (fst (eta k)) (2 + k) 2 (bound k) (bound (suc k)) (witness k))

    sq20 : Witness (cofib∙ (fst (eta 18))) 20 2 (18 , refl)
    sq20 = subst (Witness (cofib∙ (fst (eta 18))) 20 2)
      (isProp≤ (bound 18) (18 , refl)) (witness 18)

private module Whitehead = W.Whitehead.Even 8 (invIso (IsoSphereJoin 9 9)) refl tt

wη = ST.∣ Critical.w 8 ∘∙ Hopf.eta 17 ∣₂

module AtTen = Test (Critical.w 8) (Hopf.eta 17) Whitehead.whitehead-invariant Hopf.sq20
open AtTen public using (consequence) renaming (obstruction to nonzero-if)
