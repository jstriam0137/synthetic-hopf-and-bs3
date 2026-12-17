{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesMixed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using (substInPathsR)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS; σ-invSphere; invSphere'; invSphere'≡)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; EH)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

-- Flatten the pullback of a cofiber over its own path fibration.
-- Its total space is contractible, so a map from the fibre is constant
-- if it is independent of the first variable on the action cylinder.
module Cone {Y : Type₀} (f : S₊ 4 → Y) where
  C = P.cofib∙ f
  q : Y → typ C
  q = P.inr
  fibre = Σ[ y ∈ Y ] q y ≡ pt C

  act : S₊ 4 → typ (Ω C) → fibre
  act x p = f x , sym (P.push x) ∙ p

  private
    D : typ C → Type₀
    D z = z ≡ pt C
    total : isContr (Σ (typ C) D)
    total = (pt C , refl) , λ { (z , p) i → p (~ i) , λ j → p (~ i ∨ j) }
    term : S₊ 4 → Unit
    term _ = tt
    flatten = P.ΣPushout≃PushoutΣ term f D

  abstract
    constant : {Z : Type₀} (h : fibre → Z) →
      ((x : S₊ 4) (p : typ (Ω C)) → h (act x p) ≡ h (act north p)) →
      (u v : fibre) → h u ≡ h v
    constant {Z} h rule u v = cong (descend ∘ fst flatten) (isContr→isProp total
      (q (fst u) , snd u) (q (fst v) , snd v))
      where
      descend : P.PushoutΣ term f D → Z
      descend (P.inl (tt , p)) = h (act north p)
      descend (P.inr v) = h v
      descend (P.push (x , p) i) = sym
        (cong (λ a → h (f x , a)) (substInPathsR (P.push x) p) ∙ rule x p) i

reflect : S₊ 4 → S₊ 4
reflect = invSphere'

-- Normalization at the pole works without a chosen pointing of h.
reverse : {Z : Pointed₀} (h : S₊ 4 → typ (Ω Z)) (x : S₊ 4) →
  h (reflect x) ∙ sym (h north) ≡ sym (h x ∙ sym (h north))
reverse {Z} h x = sym (unfold (reflect x))
  ∙ cong (cong adj) (cong σS (invSphere'≡ x) ∙ σ-invSphere 3 x)
  ∙ cong sym (unfold x)
  where
  adj : S₊ 5 → typ Z
  adj north = pt Z
  adj south = pt Z
  adj (merid a i) = h a i
  unfold : (a : S₊ 4) → cong adj (σS a) ≡ h a ∙ sym (h north)
  unfold a = cong-∙ adj (merid a) (sym (merid north))

abstract
  balanced : {Z : Pointed₀} (h : S₊ 4 → typ (Ω (Ω Z))) (x : S₊ 4) →
    h (reflect x) ∙ h x ≡ h north ∙ h north
  balanced {Z} h x = sym (sym (assoc u (sym c) c) ∙ cong (u ∙_) (lCancel c) ∙ sym (rUnit _))
    ∙ cong (_∙ c) (sym (assoc a b (sym c))
      ∙ cong (a ∙_) (EH {A = Z} 0 b (sym c)) ∙ assoc a (sym c) b
      ∙ cong (_∙ b) (reverse {Ω Z} h x) ∙ cong (_∙ b) (symDistr b (sym c))
      ∙ sym (assoc c (sym b) b) ∙ cong (c ∙_) (lCancel b) ∙ sym (rUnit c))
    where
    a b c u : typ (Ω (Ω Z))
    a = h (reflect x)
    b = h x
    c = h north
    u = a ∙ b

open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Path using (sym≡cong-sym)
open import Cubical.HITs.Wedge.Base using (_⋁_; ⋁↪)
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import Cubical.Homotopy.Loopspace using (Ω→∘)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

-- In this range the wedge detects the whole product. Thus every map
-- out of ΩC to a truncated loop space respects loop inversion.
module Linear (C : Pointed₀) (c : isConnected 12 (typ C))
  (A : Pointed₀) (a : isConnected 7 (typ (Ω A))) (t : isOfHLevel 16 (typ (Ω A))) where
  private
    W = Ω C ⋁ Ω C
    incl : W → typ (Ω C) × typ (Ω C)
    incl = ⋁↪ {A = Ω C} {B = Ω C}
    along : isConnectedFun 15 incl
    along = isConnectedFunSubtr 15 5 incl (isConnected⋁↪ {A = Ω C} {B = Ω C} {n = 9} {m = 9}
      (isConnectedPath 11 c _ _) (isConnectedPath 11 c _ _))

  private
    module For (u : Ω C →∙ Ω A) where
      h = fst u
      hp = snd u
      eq : typ (Ω C) × typ (Ω C) → Type₀
      eq (x , y) = h (x ∙ y) ≡ h x ∙ h y
      left : (x : typ (Ω C)) → eq (x , refl)
      left x = cong h (sym (rUnit x)) ∙ rUnit (h x) ∙ cong (h x ∙_) (sym hp)
      right : (y : typ (Ω C)) → eq (refl , y)
      right y = cong h (sym (lUnit y)) ∙ lUnit (h y) ∙ cong (_∙ h y) (sym hp)
      edge : left refl ≡ right refl → (w : W) → eq (incl w)
      edge d (P.inl x) = left x
      edge d (P.inr x) = right x
      edge d (P.push tt i) = d i
      all : left refl ≡ right refl → (z : typ (Ω C) × typ (Ω C)) → eq z
      all d = Iso.inv (elim.isIsoPrecompose incl 15
        (λ z → eq z , isOfHLevelPath' 15 t _ _) along) (edge d)

      coherence : isConnected 5 (left refl ≡ right refl)
      coherence = isConnectedPath 5 (isConnectedPath 6 a _ _) _ _

      inverse : left refl ≡ right refl → (p : typ (Ω C)) → h (sym p) ≡ sym (h p)
      inverse d p = sym (assoc (sym (h p)) (h p) (h (sym p))
        ∙ cong (_∙ h (sym p)) (lCancel (h p)) ∙ sym (lUnit _))
        ∙ cong (sym (h p) ∙_) (sym (all d (p , sym p)) ∙ cong h (rCancel p) ∙ hp)
        ∙ sym (rUnit _)

  abstract
    linear : (h : S₊ 4 → Ω C →∙ Ω A) →
      T.∥ ((x : S₊ 4) (p : typ (Ω C)) → fst (h x) (sym p) ≡ sym (fst (h x) p)) ∥₁
    linear h = T.map (λ d x → For.inverse (h x) (d x))
      (Dim.sphere 4 (λ x → For.left (h x) refl ≡ For.right (h x) refl)
        (λ x → For.coherence (h x)))

private
  module Invert (X Y : Pointed₀) (h : X →∙ Ω Y) (r : X →∙ X)
    (flip : (x : typ X) → fst h (fst r x) ≡ sym (fst h x)) where
    neg : Ω Y →∙ Ω Y
    neg = sym , refl

    abstract
      inversion : (p : typ (Ω X)) → fst (Ω→ h) (fst (Ω→ r) p) ≡ fst (Ω→ h) (sym p)
      inversion p = sym (Ω→∘ h r p) ∙ cong (λ m → fst (Ω→ m) p) pointed
        ∙ Ω→∘ neg h p ∙ sym (rUnit (cong sym u)) ∙ sym (sym≡cong-sym u)
        where
        u : typ (Ω (Ω Y))
        u = fst (Ω→ h) p
        pointed : h ∘∙ r ≡ neg ∘∙ h
        pointed = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt flip)

module Stabilize (C : Pointed₀) (c : isConnected 12 (typ C)) where
  Z = Susp∙ (typ (Susp∙ (typ C)))
  abstract
    unit : C →∙ Ω (Ω Z)
    unit = Ω→ (toSuspPointed (Susp∙ (typ C))) ∘∙ toSuspPointed C
    connected : isConnectedFun 17 (fst unit)
    connected = isConnectedComp (fst (Ω→ (toSuspPointed (Susp∙ (typ C))))) (fst (toSuspPointed C)) 17
      (isConnectedΩ→ 17 (toSuspPointed (Susp∙ (typ C)))
        (isConnectedFunSubtr 18 6 (fst (toSuspPointed (Susp∙ (typ C)))) (isConnectedσ 11 {A = Susp∙ (typ C)} (isConnectedSusp 12 c))))
      (isConnectedFunSubtr 17 5 (fst (toSuspPointed C)) (isConnectedσ 10 {A = C} c))

module Tests (C Y : Pointed₀) (unit : C →∙ Ω Y) (connected : isConnectedFun 17 (fst unit)) where
  abstract
    reflect-loop : (r : C →∙ C) → ((z : typ C) → fst unit (fst r z) ≡ sym (fst unit z)) →
      (A : Type₀) → isOfHLevel 16 A → (h : typ (Ω C) → A) →
      (p : typ (Ω C)) → h (fst (Ω→ r) p) ≡ h (sym p)
    reflect-loop r flip A t h p = sym (funExt⁻ (Iso.sec e h) (fst (Ω→ r) p))
      ∙ cong (Iso.inv e h) (Invert.inversion C Y unit r flip p) ∙ funExt⁻ (Iso.sec e h) (sym p)
      where
      e : Iso (typ (Ω (Ω Y)) → A) (typ (Ω C) → A)
      e = elim.isIsoPrecompose (fst (Ω→ unit)) 16 (λ _ → A , t)
        (isConnectedΩ→ 16 unit connected)

private
  abstract
    drop-right : {A : Pointed₀} (u v w : typ (Ω A)) →
      u ∙ sym w ≡ v ∙ sym w → u ≡ v
    drop-right {A} u v w e = sym (unfold u) ∙ cong (_∙ w) e ∙ unfold v
      where
      unfold : (x : typ (Ω A)) → (x ∙ sym w) ∙ w ≡ x
      unfold x = sym (assoc x (sym w) w) ∙ cong (x ∙_) (lCancel w) ∙ sym (rUnit x)

    difference : {A : Pointed₀} (u v s t : typ (Ω A)) →
      v ∙ sym t ≡ u ∙ sym s → sym u ∙ v ≡ sym s ∙ t
    difference {A} u v s t d = drop-right {A} (sym u ∙ v) (sym s ∙ t) t
      (sym (assoc (sym u) v (sym t)) ∙ cong (sym u ∙_) d
        ∙ assoc (sym u) u (sym s) ∙ cong (_∙ sym s) (lCancel u) ∙ sym (lUnit _)
        ∙ rUnit (sym s) ∙ cong (sym s ∙_) (sym (rCancel t)) ∙ assoc (sym s) t (sym t))

    vanishing : {A : Pointed₀} (u v : typ (Ω A)) →
      sym u ∙ v ≡ refl → v ≡ u
    vanishing u v p = sym (assoc u (sym u) v ∙ cong (_∙ v) (rCancel u) ∙ sym (lUnit v))
      ∙ cong (u ∙_) p ∙ sym (rUnit u)

-- Reflecting the sphere and reversing the loop gives a positive
-- operation on the mixed quotient.
module Mixed {Y : Type₀} (f : S₊ 4 → Y) (conn : isConnectedFun 11 f)
  (r : Y → Y) (face : (x : S₊ 4) → r (f x) ≡ f (reflect x)) where
  open Cone f
  connected : isConnected 12 (typ C)
  connected = isConnectedCofib 10 {f = f} conn
  module S = Stabilize C connected

  flip : C →∙ C
  fst flip (P.inl _) = pt C
  fst flip (P.inr y) = q (r y)
  fst flip (P.push x i) = (P.push (reflect x) ∙ cong q (sym (face x))) i
  snd flip = refl

  Negative = (z : typ C) → fst S.unit (fst flip z) ≡ sym (fst S.unit z)
  reverse-fibre : fibre → fibre
  reverse-fibre (y , p) = r y , cong (fst flip) p

  base : S₊ 4 → fibre
  base x = f x , sym (P.push x)

  private
    abstract
      move : {y z : Y} (p : y ≡ z) (u : q z ≡ pt C) → Path fibre
        (y , cong q p ∙ u) (z , u)
      move {y} p = J (λ z p → (u : q z ≡ pt C) → Path fibre
        (y , cong q p ∙ u) (z , u)) (λ u → cong (y ,_) (sym (lUnit u))) p

      square : (x : S₊ 4) (p : typ (Ω C)) →
        reverse-fibre (act x p) ≡ act (reflect x) (fst (Ω→ flip) p)
      square x p = cong (r (f x) ,_)
        (cong-∙ (fst flip) (sym (P.push x)) p
          ∙ cong (_∙ cong (fst flip) p) (symDistr (P.push (reflect x)) (cong q (sym (face x))))
          ∙ sym (assoc (cong q (face x)) (sym (P.push (reflect x))) (cong (fst flip) p)))
        ∙ move (face x) _
        ∙ cong (λ z → act (reflect x) z) (rUnit (cong (fst flip) p))

      on-base : (x : S₊ 4) → reverse-fibre (base x) ≡ base (reflect x)
      on-base x = cong (r (f x) ,_) (symDistr (P.push (reflect x)) (cong q (sym (face x))))
        ∙ move (face x) _

  reversed : (fibre , base north) →∙ (fibre , base north)
  reversed = reverse-fibre , on-base north

  -- To compute the first sign one only needs constancy on the
  -- previous fibre, before passing to the cofiber.
  sum : Y → typ (Ω (Ω S.Z))
  sum y = fst S.unit (q (r y)) ∙ fst S.unit (q y)

  abstract
    negative : ((x y : Y) → sum x ≡ sum y) → T.∥ Negative ∥₁
    negative same = T.map fill-cone (Dim.sphere 4 edge λ x →
      isConnectedPathP 5 {A = λ i → goal (P.push x i)} (isConnectedPath 6
        (isConnectedSubtr 7 5 target) _ _) _ _)
      where
      target : isConnected 12 (typ (Ω (Ω S.Z)))
      target = isConnectedPath 12 (isConnectedPath 13
        (isConnectedSusp 13 (isConnectedSusp 12 connected)) _ _) _ _
      value : (x : S₊ 4) → fst S.unit (q (f x)) ≡ refl
      value x = cong (fst S.unit) (sym (P.push x)) ∙ snd S.unit
      zero : sum (f north) ≡ refl
      zero = cong₂ _∙_ (cong (fst S.unit ∘ q) (face north) ∙ value north) (value north)
        ∙ sym (rUnit _)
      goal : typ C → Type₀
      goal z = fst S.unit (fst flip z) ≡ sym (fst S.unit z)
      apex : goal (pt C)
      apex = snd S.unit ∙ cong sym (sym (snd S.unit))
      branch : (y : Y) → goal (q y)
      branch y = sym (vanishing {Ω S.Z} _ _ (zero' y))
        where
        zero' : (z : Y) → sym (fst S.unit (q (r z))) ∙ sym (fst S.unit (q z)) ≡ refl
        zero' z = EH {A = S.Z} 0 _ _ ∙ sym (symDistr _ _)
          ∙ cong sym (same z (f north) ∙ zero)
      edge : S₊ 4 → Type₀
      edge x = PathP (λ i → goal (P.push x i)) apex (branch (f x))
      fill-cone : ((x : S₊ 4) → edge x) → Negative
      fill-cone d (P.inl tt) = apex
      fill-cone d (P.inr y) = branch y
      fill-cone d (P.push x i) = d x i

  module Read (neg : Negative) (A : Pointed₀) (a : isConnected 7 (typ (Ω A)))
    (t : isOfHLevel 16 (typ (Ω A))) (h : fibre → typ (Ω A))
    (bottom : (x : S₊ 4) → h (base x) ≡ refl) where
    private
      module L = Linear C connected A a t
      module Tst = Tests C (Ω S.Z) S.unit S.connected
      zero : (x : S₊ 4) → h (act x refl) ≡ refl
      zero x = cong h (cong (f x ,_) (sym (rUnit _))) ∙ bottom x

      mixed : S₊ 4 → Ω C →∙ Ω A
      fst (mixed x) p = h (act x p) ∙ sym (h (act north p))
      snd (mixed x) = cong₂ _∙_ (zero x) (cong sym (zero north)) ∙ sym (rUnit _)

      δ : fibre → typ (Ω A)
      δ y = sym (h y) ∙ h (reverse-fibre y)

      abstract
        agree : ((x : S₊ 4) (p : typ (Ω C)) →
          fst (mixed x) (sym p) ≡ sym (fst (mixed x) p)) →
          (x : S₊ 4) (p : typ (Ω C)) → δ (act x p) ≡ δ (act north p)
        agree law x p = difference {A} _ _ _ _
          (cong₂ _∙_ (cong h (square x p)) (cong (sym ∘ h) (square north p))
            ∙ reverse {A} (λ z → h (act z (fst (Ω→ flip) p))) x
            ∙ cong sym (Tst.reflect-loop flip neg _ t (fst (mixed x)) p ∙ law x p))

        δ-zero : δ (base north) ≡ refl
        δ-zero = cong₂ _∙_ (cong sym (bottom north))
          (cong h (on-base north) ∙ bottom north) ∙ sym (rUnit _)

    abstract
      positive : T.∥ ((y : fibre) → h (reverse-fibre y) ≡ h y) ∥₁
      positive = T.map (λ law y → vanishing {A} _ _
        (constant δ (agree law) y (base north) ∙ δ-zero)) (L.linear mixed)

open import Cubical.Foundations.Isomorphism using (isoToIsEquiv)
open import Cubical.HITs.Sn using (sphereConnected)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm; isSurjective)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (module IsGroupHom)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)

-- The map from the sphere has connectivity 14. Its cofiber detects
-- precisely the missing classes in degree 14, even after embedding
-- the cofiber in a truncated loop space.
module Gap {Y : Type₀} (f : S₊ 4 → Y) (conn : isConnectedFun 14 f) where
  open Cone f
  H : Pointed₀
  H = Y , f north
  j : S₊∙ 4 →∙ H
  j = f , refl
  quotient : H →∙ C
  quotient = q , sym (P.push north)
  module L = π'LES quotient
  module G = GroupStr (snd (π'Gr 13 H))
  private
    open IsGroupHom
    term : S₊ 4 → Unit
    term _ = tt
    module BM = BlakersMassey□ term f 4 13
      (isConnected→isConnectedFun 5 (sphereConnected 4)) conn

    swap : Iso (Σ (Unit × Y) BM.PushoutPath×) fibre
    Iso.fun swap ((tt , y) , p) = y , sym p
    Iso.inv swap (y , p) = (tt , y) , sym p
    Iso.sec swap _ = refl
    Iso.ret swap _ = refl

    inclusion : S₊∙ 4 →∙ L.fib
    inclusion = Iso.fun swap ∘ BM.toPullback , refl
    bottom = π'∘∙Hom 13 inclusion
    forget = L.fib→A 13

    abstract
      onto : isSurjective bottom
      onto = post-surjective 13 inclusion (isConnectedComp _ _ 15
        (isEquiv→isConnected _ (isoToIsEquiv swap) 15)
        (isConnectedFunSubtr 15 2 _ BM.isConnected-toPullback))

      triangle : (x : π' 14 (S₊∙ 4)) → fst forget (fst bottom x) ≡ fst (π'∘∙Hom 13 j) x
      triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
        (sym (∘∙-assoc (fst , refl) inclusion u) ∙ cong (_∘∙ u) (ΣPathP (refl , sym (rUnit refl))))

      exact : (x : π' 14 H) → isInKer (L.A→B 13) x → isInIm (π'∘∙Hom 13 j) x
      exact x p = T.rec T.squash₁ (λ { (v , e) → T.map
        (λ { (a , d) → a , sym (triangle a) ∙ cong (fst forget) d ∙ e }) (onto v) })
        (L.Ker-A→B⊂Im-fib→A 13 x p)

  A : Pointed₀
  A = Tr.hLevelTrunc 17 (typ (Susp∙ (typ C))) , Tr.∣ north ∣ₕ
  private
    trunc : Susp∙ (typ C) →∙ A
    trunc = Tr.∣_∣ₕ , refl
    connected : isConnected 15 (typ C)
    connected = isConnectedCofib 13 {f = f} conn
    abstract
      unit : C →∙ Ω A
      unit = Ω→ trunc ∘∙ toSuspPointed C
      detect : isConnectedFun 16 (fst unit)
      detect = isConnectedComp (fst (Ω→ trunc)) (fst (toSuspPointed C)) 16
        (isConnectedΩ→ 16 trunc (truncation-unit-connected 17))
        (isConnectedFunSubtr 16 12 (fst (toSuspPointed C)) (isConnectedσ 13 {A = C} connected))

  test = unit ∘∙ quotient
  size : isOfHLevel 16 (typ (Ω A))
  size = isOfHLevelPath' 16 (Tr.isOfHLevelTrunc 17) _ _
  depth : isConnected 7 (typ (Ω A))
  depth = isConnectedPath 7 (isConnectedFun→isConnected 8
    (isConnectedFunCancel (fst trunc) (λ _ → tt) 7
      (isConnectedFunSubtr 7 10 (fst trunc) (truncation-unit-connected 17))
      (isConnected→isConnectedFun 8 (isConnectedSubtr 8 8 (isConnectedSusp 15 connected))))) _ _

  on-bottom : (x : S₊ 4) → fst test (f x) ≡ refl
  on-bottom x = cong (fst unit) (sym (P.push x)) ∙ snd unit

  private
    read = π'∘∙Hom 13 test
    module W = GroupStr (snd (π'Gr 13 (Ω A)))
    abstract
      kernel : (x : π' 14 H) → isInKer read x → isInIm (π'∘∙Hom 13 j) x
      kernel x p = exact x (post-injective 13 unit detect _ (agrees x ∙ p))
        where
        agrees : (v : π' 14 H) → fst (π'∘∙Hom 13 unit) (fst (L.A→B 13) v) ≡ fst read v
        agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂ (sym (∘∙-assoc unit quotient g))

  abstract
    difference-lifts : (r : H →∙ H) → ((y : Y) → fst test (fst r y) ≡ fst test y) →
      (x : π' 14 H) → isInIm (π'∘∙Hom 13 j) (x G.· G.inv (fst (π'∘∙Hom 13 r) x))
    difference-lifts r same x = kernel _ (pres· (snd read) _ _
      ∙ cong (fst read x W.·_) (presinv (snd read) _ ∙ cong W.inv (fixed x)) ∙ W.·InvR _)
      where
      fixed : (v : π' 14 H) → fst read (fst (π'∘∙Hom 13 r) v) ≡ fst read v
      fixed = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ t → same (fst g t)))
