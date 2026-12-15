{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSpectrumEta where

-- A class in stem eight commutes with η. Desuspend once and compare
-- the two orders on the join S¹⁷ * S³. The possible orientation sign
-- disappears since the inner Hopf factor is killed by two.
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
  module R = Stem 9
  module G = GroupStr (snd (R.G 1))

  -- In each comparison we start in the first chart and finish in the
  -- last. Each middle chart has its own change of coordinates.
  A = chart 3 (S₊ 17)
  B = chart 3 (S₊ 9)
  C = left 9 (S₊ 3)
  D = left 9 (S₊ 2)
  A' = left 17 (S₊ 3)
  B' = left 17 (S₊ 2)
  C' = chart 2 (S₊ 17)
  D' = chart 2 (S₊ 9)

  source : S₊ 21 ≃ S₊ 21
  source = compEquiv (invEquiv A) A'
  middle : S₊ 13 ≃ S₊ 13
  middle = compEquiv (invEquiv B) C
  middle' : S₊ 20 ≃ S₊ 20
  middle' = compEquiv (invEquiv B') C'
  target : S₊ 12 ≃ S₊ 12
  target = compEquiv (invEquiv D') D

  reflection : {X Y : Type₀} (f : X → Y) (x : Susp X)
    → suspFun f (invSusp x) ≡ invSusp (suspFun f x)
  reflection f north = refl
  reflection f south = refl
  reflection f (merid a i) = refl

  undo : (a : Bool) (x : S₊ 12) → act 12 a (act 12 a x) ≡ x
  undo false x = refl
  undo true x = invSphere² 12 x

  module Join (f : S₊ 17 → S₊ 9) (g : S₊ 3 → S₊ 2) where
    first = J.join→ f (idfun (S₊ 3))
    second = J.join→ (idfun (S₊ 9)) g
    first' = J.join→ (idfun (S₊ 17)) g
    second' = J.join→ f (idfun (S₊ 2))
    value = fst D ∘ second ∘ first ∘ invEq A

    lhs : S₊ 21 → S₊ 12
    lhs = up 10 g ∘ up 4 f
    rhs : S₊ 21 → S₊ 12
    rhs = up 3 f ∘ up 18 g

    square : (z : J.join (S₊ 17) (S₊ 3)) → second (first z) ≡ second' (first' z)
    square (J.inl x) = refl
    square (J.inr y) = refl
    square (J.push x y i) = refl

    sign-η : (b : Bool) (x : S₊ 13) → up 10 g (act 13 b x) ≡ act 12 b (up 10 g x)
    sign-η false x = refl
    sign-η true x = reflection (up 9 g) x
    sign-x : (b : Bool) (x : S₊ 20) → up 3 f (act 20 b x) ≡ act 12 b (up 3 f x)
    sign-x false x = refl
    sign-x true x = reflection (up 2 f) x
    sign-rhs : (b : Bool) (x : S₊ 21) → rhs (act 21 b x) ≡ act 12 b (rhs x)
    sign-rhs false x = refl
    sign-rhs true x = cong (up 3 f) (reflection (up 17 g) x) ∙ reflection (up 2 f) _

    abstract
      via-x : (b : Bool) → fst middle ≡ act 13 b → (x : S₊ 21) → value x ≡ act 12 b (lhs x)
      via-x b p x = let z = invEq A x in
        natural-left 9 g (first z) ∙ cong (up 10 g)
          (cong (fst C) (sym (retEq B (first z)))
            ∙ cong (fst middle) (natural 3 f z ∙ cong (up 4 f) (secEq A x))
            ∙ funExt⁻ p _) ∙ sign-η b _

      via-η : (a b c : Bool) → fst source ≡ act 21 a → fst middle' ≡ act 20 b
        → fst target ≡ act 12 c → (x : S₊ 21)
        → value x ≡ act 12 c (act 12 b (act 12 a (rhs x)))
      via-η a b c p q r x = let z = invEq A x in
        cong (fst D) (square z ∙ sym (retEq D' (second' (first' z))))
        ∙ funExt⁻ r _
        ∙ cong (act 12 c) (natural 2 f (first' z)
          ∙ cong (up 3 f) (cong (fst C') (sym (retEq B' (first' z)))
            ∙ cong (fst middle') (natural-left 17 g z ∙ cong (up 18 g) (funExt⁻ p _))
            ∙ funExt⁻ q _)
          ∙ sign-x b _ ∙ cong (act 12 b) (sign-rhs a x))

    Fixed = (b : Bool) (x : S₊ 21) → act 12 b (rhs x) ≡ rhs x

    abstract
      comparison : Fixed → PT.∥ lhs ≡ rhs ∥₁
      comparison fixed = PT.rec2 PT.squash₁
        (λ { (d , s) (a , p) → PT.map2 (λ { (b , q) (c , r) → funExt λ x →
          sym (undo d (lhs x)) ∙ cong (act 12 d)
            (sym (via-x d s x) ∙ via-η a b c p q r x
              ∙ cong (act 12 c) (cong (act 12 b) (fixed a x) ∙ fixed b x) ∙ fixed c x)
            ∙ fixed d x }) (On.sign 18 middle') (On.sign 10 target) })
        (On.sign 11 middle) (On.sign 19 source)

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
        inverse : (x : S₊ 21) → fst (-Π w) x ≡ fst w (invSphere' x)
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
      (fst (isConnectedPathP 1 {A = λ i → p i (ptSn 21) ≡ ptSn 12}
        (isConnectedPath 2 (isConnectedSubtr 3 10 (sphereConnected 12)) _ _) (snd v) (snd w)))

    compare : (f : S₊ 17 → S₊ 9) (g : S₊ 3 → S₊ 2) (v w : R.Representative 0)
      → fst v ≡ up 9 g ∘ up 3 f → fst w ≡ up 2 f ∘ up 17 g
      → pos 2 ℤ[ R.G 0 ]· ∣ w ∣₂ ≡ GroupStr.1g (snd (R.G 0))
      → ∣ v ∣₂ ≡ ∣ w ∣₂
    compare f g v w p q two = PT.rec (ST.squash₂ _ _)
      (λ h → sym (retEq e ∣ v ∣₂)
        ∙ cong (invEq e) (pointed (suspMap 19 v) (suspMap 19 w) (pv ∙ h ∙ sym qw))
        ∙ retEq e ∣ w ∣₂)
      (PT.rec PT.squash₁ Jn.comparison (Jn.fixed (suspMap 19 w) qw twice))
      where
      module Jn = Join f g
      e : fst (R.G 0) ≃ fst (R.G 1)
      e = fst (R.step 0)
      hom : GroupHom (R.G 0) (R.G 1)
      hom = GroupEquiv→GroupHom (R.step 0)

      pv : fst (suspMap 19 v) ≡ Jn.lhs
      pv = sym (cong fst (Pre.With.to-normal v)) ∙ cong suspFun p
        ∙ suspFunComp (up 9 g) (up 3 f)
      qw : fst (suspMap 19 w) ≡ Jn.rhs
      qw = sym (cong fst (Pre.With.to-normal w)) ∙ cong suspFun q
        ∙ suspFunComp (up 2 f) (up 17 g)
      twice : pos 2 ℤ[ R.G 1 ]· ∣ suspMap 19 w ∣₂ ≡ G.1g
      twice = sym (homPresℤ· hom ∣ w ∣₂ (pos 2)) ∙ cong (fst hom) two
        ∙ IsGroupHom.pres1 (snd hom)

open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import StableStems.ClassicalLow using (first; first-at-one)
open import Cubical.Data.Unit using (tt)
open import HopfProducts using (module Suspensions)
import HopfKernel.Brunerie as Critical

module E = Suspensions 1 HopfMap

-- These two homomorphisms act directly on the first stable spheres.
left-η right-η : fst (Stem.G 8 0) → fst (Stem.G 9 0)
left-η x = ST.map (E.marked 8 ∘∙_) (fst (fst (Stem.stabilize 8 2)) x)
right-η x = ST.map (_∘∙ E.marked 16) (fst (fst (Stem.stabilize 8 1)) x)

private
  module Q = Critical.Critical 7
  open IsGroupHom
  module H = GroupStr (snd (R.G 0))

  abstract
    twice : (x : fst (Stem.G 8 0)) → pos 2 ℤ[ R.G 0 ]· right-η x ≡ H.1g
    twice x = ST.elim {A = Stem.Representative 8 1}
      (λ v → isProp→isSet {A = pos 2 ℤ[ R.G 0 ]· ST.map (_∘∙ E.marked 16) v ≡ H.1g}
        (H.is-set _ _)) step (fst (fst (Stem.stabilize 8 1)) x)
      where
      step : (a : Stem.Representative 8 1) → pos 2 ℤ[ R.G 0 ]· ∣ a ∘∙ E.marked 16 ∣₂ ≡ H.1g
      step a = sym (homPresℤ· (π'∘∙Hom 19 a) ∣ E.marked 16 ∣₂ (pos 2))
        ∙ cong (fst (π'∘∙Hom 19 a))
          (cong (pos 2 ℤ[ Stem.G 1 16 ]·_) (sym (first-at-one 16))
            ∙ sym (homPresℤ· (GroupEquiv→GroupHom (first 16)) (1 , tt) (pos 2))
            ∙ pres1 (snd (first 16)))
        ∙ pres1 (snd (π'∘∙Hom 19 a))

    commute-down : (x : fst Q.G) → left-η (fst Q.E x) ≡ right-η (fst Q.E x)
    commute-down = ST.elim (λ _ → ST.isSetPathImplicit) step
      where
      step : (f : S₊∙ 17 →∙ S₊∙ 9) → left-η (fst Q.E ∣ f ∣₂) ≡ right-η (fst Q.E ∣ f ∣₂)
      step f = compare (fst f) (fst HopfMap) (E.marked 8 ∘∙ F.marked 2)
        (F.marked 1 ∘∙ E.marked 16)
        (sym (cong fst (cong₂ _∘∙_ (E.agrees 8) (F.agrees 2))))
        (sym (cong fst (cong₂ _∘∙_ (F.agrees 1) (E.agrees 16))))
        (twice (fst Q.E ∣ f ∣₂))
        where module F = Suspensions 8 f

abstract
  commute : (x : fst (Stem.G 8 0)) → left-η x ≡ right-η x
  commute x = PT.rec (ST.squash₂ _ _) (λ { (v , p) →
    sym (cong left-η p) ∙ commute-down v ∙ cong right-η p }) (Q.suspension-onto x)
