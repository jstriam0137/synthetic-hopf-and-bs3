{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaSigma where

-- Compare ησ and ση one suspension into the stable range. The two
-- orders of acting on the factors of S¹⁵ * S³ agree. The orientations
-- of the join coordinates disappear since ση is killed by two.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; invSphere'; invSphere'≡; invSphere²)
open import Cubical.HITs.Susp using (Susp; north; south; merid; invSusp; suspFun; suspFunComp)
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedPathP; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (-Π; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.JamesJoin using (chart; left; natural; natural-left; up)
open import SphereChartSign using (act; module On)
import StemSeven.EtaPre as Pre

private
  module R = Stem 8
  module G = GroupStr (snd (R.G 1))

  -- In each comparison we start in the first chart and finish in the
  -- last. Each middle chart has its own change of coordinates.
  A = chart 3 (S₊ 15)
  B = chart 3 (S₊ 8)
  C = left 8 (S₊ 3)
  D = left 8 (S₊ 2)
  A' = left 15 (S₊ 3)
  B' = left 15 (S₊ 2)
  C' = chart 2 (S₊ 15)
  D' = chart 2 (S₊ 8)

  source : S₊ 19 ≃ S₊ 19
  source = compEquiv (invEquiv A) A'
  middle : S₊ 12 ≃ S₊ 12
  middle = compEquiv (invEquiv B) C
  middle' : S₊ 18 ≃ S₊ 18
  middle' = compEquiv (invEquiv B') C'
  target : S₊ 11 ≃ S₊ 11
  target = compEquiv (invEquiv D') D

  reflection : {X Y : Type₀} (f : X → Y) (x : Susp X)
    → suspFun f (invSusp x) ≡ invSusp (suspFun f x)
  reflection f north = refl
  reflection f south = refl
  reflection f (merid a i) = refl

  undo : (a : Bool) (x : S₊ 11) → act 11 a (act 11 a x) ≡ x
  undo false x = refl
  undo true x = invSphere² 11 x

  module Join (f : S₊ 15 → S₊ 8) (g : S₊ 3 → S₊ 2) where
    first = J.join→ f (idfun (S₊ 3))
    second = J.join→ (idfun (S₊ 8)) g
    first' = J.join→ (idfun (S₊ 15)) g
    second' = J.join→ f (idfun (S₊ 2))
    value = fst D ∘ second ∘ first ∘ invEq A

    lhs : S₊ 19 → S₊ 11
    lhs = up 9 g ∘ up 4 f
    rhs : S₊ 19 → S₊ 11
    rhs = up 3 f ∘ up 16 g

    square : (z : J.join (S₊ 15) (S₊ 3)) → second (first z) ≡ second' (first' z)
    square (J.inl x) = refl
    square (J.inr y) = refl
    square (J.push x y i) = refl

    sign-η : (b : Bool) (x : S₊ 12) → up 9 g (act 12 b x) ≡ act 11 b (up 9 g x)
    sign-η false x = refl
    sign-η true x = reflection (up 8 g) x
    sign-σ : (b : Bool) (x : S₊ 18) → up 3 f (act 18 b x) ≡ act 11 b (up 3 f x)
    sign-σ false x = refl
    sign-σ true x = reflection (up 2 f) x
    sign-rhs : (b : Bool) (x : S₊ 19) → rhs (act 19 b x) ≡ act 11 b (rhs x)
    sign-rhs false x = refl
    sign-rhs true x = cong (up 3 f) (reflection (up 15 g) x) ∙ reflection (up 2 f) _

    abstract
      via-σ : (b : Bool) → fst middle ≡ act 12 b → (x : S₊ 19) → value x ≡ act 11 b (lhs x)
      via-σ b p x = let z = invEq A x in
        natural-left 8 g (first z) ∙ cong (up 9 g)
          (cong (fst C) (sym (retEq B (first z)))
            ∙ cong (fst middle) (natural 3 f z ∙ cong (up 4 f) (secEq A x))
            ∙ funExt⁻ p _) ∙ sign-η b _

      via-η : (a b c : Bool) → fst source ≡ act 19 a → fst middle' ≡ act 18 b
        → fst target ≡ act 11 c → (x : S₊ 19)
        → value x ≡ act 11 c (act 11 b (act 11 a (rhs x)))
      via-η a b c p q r x = let z = invEq A x in
        cong (fst D) (square z ∙ sym (retEq D' (second' (first' z))))
        ∙ funExt⁻ r _
        ∙ cong (act 11 c) (natural 2 f (first' z)
          ∙ cong (up 3 f) (cong (fst C') (sym (retEq B' (first' z)))
            ∙ cong (fst middle') (natural-left 15 g z ∙ cong (up 16 g) (funExt⁻ p _))
            ∙ funExt⁻ q _)
          ∙ sign-σ b _ ∙ cong (act 11 b) (sign-rhs a x))

    Fixed = (b : Bool) (x : S₊ 19) → act 11 b (rhs x) ≡ rhs x

    abstract
      comparison : Fixed → PT.∥ lhs ≡ rhs ∥₁
      comparison fixed = PT.rec2 PT.squash₁
        (λ { (d , s) (a , p) → PT.map2 (λ { (b , q) (c , r) → funExt λ x →
          sym (undo d (lhs x)) ∙ cong (act 11 d)
            (sym (via-σ d s x) ∙ via-η a b c p q r x
              ∙ cong (act 11 c) (cong (act 11 b) (fixed a x) ∙ fixed b x) ∙ fixed c x)
            ∙ fixed d x }) (On.sign 16 middle') (On.sign 9 target) })
        (On.sign 10 middle) (On.sign 17 source)

    abstract
      -- A reflected representative is the inverse in the homotopy group.
      -- For a class killed by two, forget the resulting pointed homotopy.
      fixed : (w : R.Representative 1) → fst w ≡ rhs
        → pos 2 ℤ[ R.G 1 ]· ∣ w ∣₂ ≡ G.1g → PT.∥ Fixed ∥₁
      fixed w p two = PT.map make (Iso.fun (ST.PathIdTrunc₀Iso {a = w} {b = -Π w}) equal)
        where
        equal : ∣ w ∣₂ ≡ ∣ -Π w ∣₂
        equal = GroupTheory.invUniqueL (R.G 1) {g = ∣ w ∣₂} {h = ∣ w ∣₂}
          (cong (∣ w ∣₂ G.·_) (sym (G.·IdR ∣ w ∣₂)) ∙ two)
        inverse : (x : S₊ 19) → fst (-Π w) x ≡ fst w (invSphere' x)
        inverse north = refl
        inverse south = refl
        inverse (merid a i) = refl
        make : w ≡ -Π w → Fixed
        make h false x = refl
        make h true x = sym (sign-rhs true x) ∙ sym (funExt⁻ p _)
          ∙ cong (fst w) (sym (invSphere'≡ x)) ∙ sym (inverse x)
          ∙ cong (λ z → fst z x) (sym h) ∙ funExt⁻ p x

  abstract
    -- Simple connectivity lets us recover equality of pointed classes.
    pointed : (v w : R.Representative 1) → fst v ≡ fst w → ∣ v ∣₂ ≡ ∣ w ∣₂
    pointed v w p = Tr.rec (ST.squash₂ _ _) (λ q → cong ∣_∣₂ (ΣPathP (p , q)))
      (fst (isConnectedPathP 1 {A = λ i → p i (ptSn 19) ≡ ptSn 11}
        (isConnectedPath 2 (isConnectedSubtr 3 9 (sphereConnected 11)) _ _) (snd v) (snd w)))

    compare : (f : S₊ 15 → S₊ 8) (g : S₊ 3 → S₊ 2) (v w : R.Representative 0)
      → fst v ≡ up 8 g ∘ up 3 f → fst w ≡ up 2 f ∘ up 15 g
      → pos 2 ℤ[ R.G 0 ]· ∣ w ∣₂ ≡ GroupStr.1g (snd (R.G 0))
      → ∣ v ∣₂ ≡ ∣ w ∣₂
    compare f g v w p q two = PT.rec (ST.squash₂ _ _)
      (λ h → sym (retEq e ∣ v ∣₂)
        ∙ cong (invEq e) (pointed (suspMap 17 v) (suspMap 17 w) (pv ∙ h ∙ sym qw))
        ∙ retEq e ∣ w ∣₂)
      (PT.rec PT.squash₁ Jn.comparison (Jn.fixed (suspMap 17 w) qw twice))
      where
      module Jn = Join f g
      e : fst (R.G 0) ≃ fst (R.G 1)
      e = fst (R.step 0)
      hom : GroupHom (R.G 0) (R.G 1)
      hom = GroupEquiv→GroupHom (R.step 0)

      pv : fst (suspMap 17 v) ≡ Jn.lhs
      pv = sym (cong fst (Pre.With.to-normal v)) ∙ cong suspFun p
        ∙ suspFunComp (up 8 g) (up 3 f)
      qw : fst (suspMap 17 w) ≡ Jn.rhs
      qw = sym (cong fst (Pre.With.to-normal w)) ∙ cong suspFun q
        ∙ suspFunComp (up 2 f) (up 15 g)
      twice : pos 2 ℤ[ R.G 1 ]· ∣ suspMap 17 w ∣₂ ≡ G.1g
      twice = sym (homPresℤ· hom ∣ w ∣₂ (pos 2)) ∙ cong (fst hom) two
        ∙ IsGroupHom.pres1 (snd hom)

open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfProducts using (module Suspensions)

module Marked (f : S₊∙ 15 →∙ S₊∙ 8) (g : S₊∙ 3 →∙ S₊∙ 2)
  (η : S₊∙ 11 →∙ S₊∙ 10) (η-agrees : Suspensions.S.pointed 1 g 7 ≡ η)
  (z : fst (R.G 0)) (mark : ∣ Suspensions.marked 7 f 1 ∘∙ Suspensions.marked 1 g 14 ∣₂ ≡ z)
  (two : pos 2 ℤ[ R.G 0 ]· z ≡ GroupStr.1g (snd (R.G 0))) where
  private
    module S = Suspensions 7 f
    module E = Suspensions 1 g
    module C = PointedArrow η

  σ₁₁ : S₊∙ 18 →∙ S₊∙ 11
  σ₁₁ = S.marked 2

  abstract
    commute : ∣ η ∘∙ σ₁₁ ∣₂ ≡ z
    commute = compare (fst f) (fst g) (η ∘∙ σ₁₁) (S.marked 1 ∘∙ E.marked 14)
      (sym (cong fst (cong₂ _∘∙_ η-agrees (S.agrees 2))))
      (sym (cong fst (cong₂ _∘∙_ (S.agrees 1) (E.agrees 14))))
      (cong (pos 2 ℤ[ R.G 0 ]·_) mark ∙ two) ∙ mark

    killed : ST.map (C.quotient ∘∙_) z ≡ 1π' 18
    killed = cong (ST.map (C.quotient ∘∙_)) (sym commute)
      ∙ cong ∣_∣₂ (sym (∘∙-assoc C.quotient η σ₁₁) ∙ cong (_∘∙ σ₁₁) C.quotient-null
        ∙ constantPointed≡ (const∙ _ _ ∘∙ σ₁₁) refl)

open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import BS3OctonionicProjection using (projection)
open import MarkedProducts using (ση; twice-ση)
open import ConeMarked using (η₁₀)

open Marked projection HopfMap η₁₀ (Suspensions.agrees 1 HopfMap 7) ση refl twice-ση public
