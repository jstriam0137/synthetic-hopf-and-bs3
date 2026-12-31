{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenCubicLetters where

-- A class through a Moore space is a Toda bracket in the
-- Blakers–Massey range. Both letters here have period three.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import FourteenCircleImage as Eval using (Stable)

private module FourteenCubicPair where
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat using (ℕ; _+_; _·_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; GroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.CircleExponents using (Exponent)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
  open import Cubical.Foundations.Univalence using (ua)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.Truncation as Tr
  open import StemSeven.NineRunExcision using (up; quotient)
  open import StemSeven.PairCollapse using (pair)
  open import StemSeven.CellCollapse using (collapse)
  open import StemSeven.TorsionTransfer using (Inverse; inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import FourteenCircleLayer as L using (S; move)
  open import StableStems.ClassicalLow using (first)
  open import StableSecond using (second-stem)
  open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
  import SuspendedClasses
  import LongMoorePairs as Old
  import MooreIncidence as M
  open ST using (∣_∣₂)

  -- The only pair that can support the 3-primary image of evaluation is
  -- the third one. A factorization records a genuine composite with its
  -- class unchanged, so it can also be used for upper bounds on the rank.
  Via : Pointed₀ → fst Stable → Type₀
  Via X t = T.∥ Σ[ f ∈ (X →∙ S₊∙ 16) ] isInIm (π'∘∙Hom 29 f) t ∥₁

  abstract
    transport-via : {A : Type₀} (Y : Pointed₀) → A ≃ typ Y → isConnected 2 (typ Y) →
      (x : A) (t : fst Stable) → Via (A , x) t → Via Y t
    transport-via Y e c = subst (λ X → (x : X) (t : fst Stable) → Via (X , x) t → Via Y t)
      (sym (ua e)) (λ x t p → Tr.rec T.squash₁ (λ q → subst (λ y → Via (typ Y , y) t) q p)
        (fst (isConnectedPath 1 c x (pt Y))))

  private
    W = S₊∙ 16
    d = degree 15 2
    m = fst d
    G₁ = π'Gr 16 W
    H = π'Gr 17 W

    abstract
      base : (z : S₊ 16) → T.∥ z ≡ pt W ∥₁
      base z = Tr.rec T.squash₁ (λ q → T.∣ q ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 15 (sphereConnected 16)) z (pt W)))

      first-zero : (f : S₊ 17 → S₊ 16) → T.∥ ((x : S₊ 17) → m (f x) ≡ pt W) ∥₁
      first-zero f = T.rec T.squash₁ (λ p → T.map (λ q x → cong (λ z → fst z x) q)
        (Iso.fun ST.PathIdTrunc₀Iso (M.Action.scale 14 15 (13 , refl) {2} d
          (pos 2 , refl , sym (pinchMultiple-class 15 2 (idfun∙ _))) ∣ f , p ∣₂
          ∙ Chart.period 1 G₁ (first 13) ∣ f , p ∣₂))) (base (f (ptSn 17)))

      second-zero : (f : S₊ 18 → S₊ 16) → T.∥ ((x : S₊ 18) → m (f x) ≡ pt W) ∥₁
      second-zero f = T.rec T.squash₁ (λ p → T.map (λ q x → cong (λ z → fst z x) q)
        (Iso.fun ST.PathIdTrunc₀Iso (M.Action.scale 14 16 (12 , refl) {2} d
          (pos 2 , refl , sym (pinchMultiple-class 15 2 (idfun∙ _))) ∣ f , p ∣₂
          ∙ Chart.period 1 H (second-stem 12) ∣ f , p ∣₂))) (base (f (ptSn 18)))

    module Two (a : S₊ 17 → S₊ 17) (f : P.cofib a → S₊ 16)
      (p : (x : S₊ 17) → m (f (P.inr x)) ≡ pt W) where
      v : S₊ 18 → S₊ 16
      v north = m (f (P.inl tt))
      v south = pt W
      v (merid x i) = (cong (m ∘ f) (P.push x) ∙ p (a x)) i

      compare : (x : P.cofib a) → m (f x) ≡ v (collapse x)
      compare (P.inl tt) = refl
      compare (P.inr y) = p y
      compare (P.push x i) j = compPath-filler (cong (m ∘ f) (P.push x)) (p (a x)) j i

    Clear : Type₀ → Type₀
    Clear A = (f : A → S₊ 16) → T.∥ ((x : A) → m (m (f x)) ≡ pt W) ∥₁
    abstract
      initial : (a : S₊ 17 → S₊ 17) → Clear (P.cofib a)
      initial a f = T.rec T.squash₁ (λ p → T.map (λ q x →
        cong m (Two.compare a f p x) ∙ q (collapse x)) (second-zero (Two.v a f p)))
        (first-zero (f ∘ P.inr))

      bottom-null : (a : S₊ 3 → S₊ 3) → Clear (typ (S (P.cofib a)))
      bottom-null a = subst Clear (ua (quotient 14 a (idEquiv _))) (initial (up 14 a))

      twice : (x : fst Stable) → fst (π'∘∙Hom 29 d) x ≡ pos 2 ℤ[ Stable ]· x
      twice = M.Action.scale 14 28 (0 , refl) {2} d
        (pos 2 , refl , sym (pinchMultiple-class 15 2 (idfun∙ _)))

    module Collapse {A Y : Pointed₀} (i : A →∙ Y) (f : Y →∙ W)
      (p : (x : typ A) → m (m (fst f (fst i x))) ≡ pt W) where
      v : P.cofib (fst i) → S₊ 16
      v (P.inl tt) = pt W
      v (P.inr y) = m (m (fst f y))
      v (P.push x j) = p x (~ j)
      g : P.cofib∙ (fst i) →∙ W
      g = v , refl
      j : Y →∙ P.cofib∙ (fst i)
      j = P.inr , sym (cong P.inr (snd i)) ∙ sym (P.push (pt A))

      abstract
        value : (x : π' 30 Y) → fst (π'∘∙Hom 29 g) (fst (π'∘∙Hom 29 j) x)
          ≡ pos 4 ℤ[ Stable ]· (fst (π'∘∙Hom 29 f) x)
        value = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          SuspendedClasses.pointed (isConnectedSubtr 3 14 (sphereConnected 16))
            (g ∘∙ (j ∘∙ u)) (d ∘∙ (d ∘∙ (f ∘∙ u))) refl
          ∙ twice ∣ d ∘∙ (f ∘∙ u) ∣₂ ∙ cong (pos 2 ℤ[ Stable ]·_) (twice ∣ f ∘∙ u ∣₂)
          ∙ sym (multiply Stable ∣ f ∘∙ u ∣₂ 2 2)

  abstract
    bottom : {Y : Pointed₀} (a : S₊ 3 → S₊ 3) (i : S (P.cofib a) →∙ Y)
      (t : fst Stable) → Period 3 Stable t → Via Y t → Via (P.cofib∙ (fst i)) t
    bottom a i t u = T.rec T.squash₁ (λ { (f , r) → T.rec2 T.squash₁ (λ { p (x , q) →
      T.∣ Collapse.g i f p , T.∣ fst (π'∘∙Hom 29 (Collapse.j i f p)) x ,
        Collapse.value i f p x ∙ cong (pos 4 ℤ[ Stable ]·_) q
        ∙ sym (GroupStr.·IdR (snd Stable) _) ∙ snd (inverse 3 4 1 1 refl) Stable t u ∣₁ ∣₁ })
        (bottom-null a (fst f ∘ fst i)) r })

  module Step (n : ℕ) {A : Type₀} (a : S₊ (4 + n) → A) (b : S₊ (5 + n) → P.cofib a)
      (c : isConnected 4 A) where
    open L.Pair n a b c using (module E; B; Y; i; f; g)
    j = π'∘∙Hom 29 E.j
    X = π'Gr 29 (S A)
    Z = π'Gr 29 (S B)

    abstract
      descend : (h : ℕ) → Inverse 3 h → Exponent h (π'Gr 29 Y) →
        (t : fst Stable) → Period 3 Stable t → Via (S B) t → Via (S A) t
      descend h (k , r) high t u = T.rec T.squash₁ (λ { (v , q) → T.rec T.squash₁ (λ { (x , p) →
        T.map (λ { (w , e) → (v ∘∙ i) , T.∣ pos k ℤ[ X ]· w ,
          homPresℤ· (π'∘∙Hom 29 (v ∘∙ i)) w (pos k) ∙ cong (pos k ℤ[ Stable ]·_)
            (assoc v w ∙ cong (fst (π'∘∙Hom 29 v)) e ∙ homPresℤ· (π'∘∙Hom 29 v) x (pos h)
              ∙ cong (pos h ℤ[ Stable ]·_) p) ∙ r Stable t u ∣₁ })
          (E.kernel _ (homPresℤ· j x (pos h) ∙ target (fst j x))) }) q })
        where
        target : Exponent h (π'Gr 29 E.Y)
        target = move Y (compEquiv (quotient 14 f (pair a b)) (invEquiv (quotient 14 g (idEquiv _))))
          (isConnectedSubtr 2 3 (Old.bottom (14 + n) (up 14 g))) high (pt E.Y)
        assoc : (v : S B →∙ W) (w : fst X) →
          fst (π'∘∙Hom 29 (v ∘∙ i)) w ≡ fst (π'∘∙Hom 29 v) (fst (π'∘∙Hom 29 i) w)
        assoc v = ST.elim (λ _ → ST.isSetPathImplicit) λ w → cong ∣_∣₂ (∘∙-assoc v i w)

  open import EightIncidence using (Model; stages)
  open import SevenIncidence using (Long)
  open import StemSeven.EnhancedChain using (Enhanced)
  import FourteenCirclePairs as Pairs
  import FourteenCircleThree as Bounds
  import EnhancedDegrees as D
  import CircleSixPair

  module On (s : Model) where
    open Bounds.On s using (module A₃; module A₄; module A₅; module A₆; module A₇; module A₈; module M; module R)
    open Model s using (earlier; a₁₅)
    open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
    open Enhanced e using (a₃; a₄; a₅; a₆; a₇; a₈; a₉; a₁₀)

    module For (x : fst Eval.G) where
      v = fst Eval.E x
      t = Bounds.three x
      abstract
        eight : Via (S A₈.B) v
        eight = T.∣ R.f , R.factors x ∣₁

        seven : Via (S A₇.B) v
        seven = Step.descend 10 a₁₄ a₁₅ A₇.next 2 (inverse 3 2 2 1 refl)
          (Pairs.Eight.bound A₈.g (Model.pointed s)) v t eight

        six : Via (S A₆.B) v
        six = Step.descend 8 a₁₂ a₁₃ A₆.next 1 (inverse 3 1 1 0 refl)
          (Pairs.Seven.bound A₇.g (Long.pointed earlier)) v t seven

        five : Via (S A₅.B) v
        five = Step.descend 6 a₁₀ a₁₁ A₅.next 1 (inverse 3 1 1 0 refl)
          (Pairs.Six.bound A₆.g (CircleSixPair.On.pointed earlier)) v t six

        four : Via (S A₄.B) v
        four = Step.descend 4 a₈ a₉ A₄.next 5 (inverse 3 5 2 3 refl)
          (Pairs.Five.bound A₅.g (D.On.five e)) v t five

        three : Via (S A₃.B) v
        three = Step.descend 2 a₆ a₇ A₃.next 4 (inverse 3 4 1 1 refl)
          (Pairs.Four.bound A₄.g M.degree₄) v t four

        moore : Via A₃.Y v
        moore = transport-via A₃.Y (compEquiv (quotient 14 A₃.f (pair a₄ a₅))
            (invEquiv (quotient 14 A₃.g (idEquiv _))))
          (isConnectedSubtr 2 3 (Old.bottom 14 (up 14 A₃.g))) (pt A₃.E.Y)
          v (bottom a₃ A₃.i v t three)

  open import CellObstruction using (Degree)
  open import Cubical.Data.Sigma using (_×_)

  abstract
    factorization : T.∥ Σ[ u ∈ (S₊∙ 19 →∙ S₊∙ 19) ] Degree 18 u 3 ×
      ((x : fst Eval.G) → Via (P.cofib∙ (fst u)) (fst Eval.E x)) ∥₁
    factorization = T.rec T.squash₁ (λ s → T.map (λ { (p , d) →
      (up 14 (Bounds.On.A₃.g s) , refl) ,
        D.suspend-degree 14 4 3 (Bounds.On.A₃.g s , p) d , On.For.moore s })
      (Bounds.On.M.degree₃ s)) stages

open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThreeByThree using (Period)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class; source-degree)
open FourteenCubicPair using (Via; factorization; transport-via)
import HigherStems.Toda as Toda
import MooreOrientation
import MooreIncidence as M
import ConeCoextension
import TodaFromCone

F = S₊∙ 19 →∙ S₊∙ 16
G = S₊∙ 29 →∙ S₊∙ 19
L = π'Gr 18 (S₊∙ 16)
R = π'Gr 28 (S₊∙ 19)
d = degree 18 3
C = P.cofib∙ (fst d)
Letters : fst Stable → Type₀
Letters x = T.∥ Σ[ f ∈ F ] Σ[ h ∈ G ] Period 3 L ∣ f ∣₂ × Period 3 R ∣ h ∣₂ ×
  Toda.Bracket.Member f d h x ∥₁

abstract
  triple : (v : fst R) → fst (π'∘∙Hom 28 d) v ≡ pos 3 ℤ[ R ]· v
  triple = M.Action.scale 17 27 (7 , refl) {3} d
    (pos 3 , refl , sym (pinchMultiple-class 18 3 (idfun∙ _)))

private
  abstract
    connected : isConnectedFun 16 (fst d)
    connected = isConnectedFunCancel' (fst d) (λ _ → tt) 16
      (isConnected→isConnectedFun _ (isConnectedSubtr 17 3 (sphereConnected 19)))
      (isConnected→isConnectedFun _ (isConnectedSubtr 16 4 (sphereConnected 19)))

    cone : isConnected 2 (typ C)
    cone = isConnectedSubtr 2 15 (isConnectedCofib 15 {f = fst d} connected)

  module Co = ConeCoextension.For d {15} {14} (isConnectedSubtr 16 4 (sphereConnected 19))
    connected 28 (0 , refl) using (module At)

  module At (r : C →∙ S₊∙ 16) where
    module A = TodaFromCone.Over d r using (module With; f; left)
    abstract
      read : (v : π' 30 C) → Letters (fst (π'∘∙Hom 29 r) v)
      read = ST.elim (λ _ → isProp→isSet T.squash₁) λ u →
        T.map (λ { (h , q , e) → A.f , h ,
          sym (source-degree 18 3 A.f) ∙ cong ∣_∣₂ A.left ,
          sym (triple ∣ h ∣₂) ∙ cong ∣_∣₂ q ,
          subst (Toda.Bracket.Member A.f d h) (cong (λ w → ∣ r ∘∙ w ∣₂) (sym e)) (A.With.member h q) })
          (Co.At.onto A.f u)

abstract
  moore : (x : fst Eval.G) → Via C (fst Eval.E x)
  moore x = T.rec T.squash₁ (λ { (u , p , q) → T.rec T.squash₁ (λ e →
    transport-via C e cone (pt (P.cofib∙ (fst u))) (fst Eval.E x) (q x))
    (MooreOrientation.At.orient 18 2 u p) }) factorization

  letters : (x : fst Eval.G) → Letters (fst Eval.E x)
  letters x = T.rec T.squash₁ (λ { (r , m) → T.rec T.squash₁ (λ { (v , t) →
    subst Letters t (At.read r v) }) m }) (moore x)

-- Reduce all left and right letters to the marked generators.
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; _·_; ·-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import VanishingClient using (fourth)
open import ThreeByThree using (send)
import HigherStems.TodaNullVariation as Variation
import HigherStems.TodaNaturality as Natural
import BetaOne as B
import ThirdEndpoints
import TenthComplete as Ten
import TenthMarks
import CubicMarked
import TodaCoset
open IsGroupHom

α = B.α₁ 11
β = Ten.Stable.beta 7
private
  A = Stem.G 11 6
  e = CubicMarked.Integral.stable 6
  module Z = Chart 503 A e using (generates; generator)
  module U = GroupStr (snd Stable)
  module P₁ = ThirdEndpoints.Axis 11 using (multiple)
  module P₂ = Chart 5 R (Ten.stable 7) using (generates; generator)
  post = π'∘∙Hom 29 α

product : fst Stable
product = fst post Z.generator

-- Each choice in the marked bracket gives the same spanning pair
-- up to adding a multiple of the marked product.
Spans : fst Stable → fst Stable → Type₀
Spans y x = T.∥ Σ[ j ∈ ℕ ] Σ[ k ∈ ℕ ]
  (pos j ℤ[ Stable ]· y) U.· (pos k ℤ[ Stable ]· product) ≡ x ∥₁

private
  abstract
    right : Period 3 R β
    right = send {n = 3} (GroupEquiv→GroupHom (Stem.stabilize 10 7)) TenthMarks.β₁ TenthMarks.three

    alpha : (a : F) → Period 3 L ∣ a ∣₂ →
      Σ[ n ∈ ℕ ] ∣ degree 15 n ∘∙ α ∣₂ ≡ ∣ a ∣₂
    alpha a u = let n , t = P₁.multiple ∣ α ∣₂ ∣ a ∣₂ (B.three 11 , B.nonzero 11) u
      in n , M.Action.scale 14 17 (11 , refl) {n} (degree 15 n)
        (pos n , refl , sym (pinchMultiple-class 15 n (idfun∙ _))) ∣ α ∣₂ ∙ t

    beta : (x : fst R) → Period 3 R x → Σ[ n ∈ ℕ ] pos n ℤ[ R ]· β ≡ x
    beta x u = n , cong (pos n ℤ[ R ]·_) (sym mark) ∙ sym (multiply R P₂.generator n 4)
      ∙ cong (λ j → pos j ℤ[ R ]· P₂.generator) (·-comm n 4)
      ∙ multiply R P₂.generator 4 n ∙ cong (pos 4 ℤ[ R ]·_) (P₂.generates x)
      ∙ sym (GroupStr.·IdR (snd R) _) ∙ snd (inverse 3 4 1 1 refl) R x u
      where
      n : ℕ
      n = fst (invEq (fst (Ten.stable 7)) x)
      mark : pos 4 ℤ[ R ]· P₂.generator ≡ β
      mark = sym (homPresℤ· (GroupEquiv→GroupHom (Ten.stable 7)) (1 , tt) (pos 4)) ∙ Ten.Stable.residue-four 7

    target : (n : ℕ) (x : fst Stable) →
      fst (π'∘∙Hom 29 (degree 15 n)) x ≡ pos n ℤ[ Stable ]· x
    target n = M.Action.scale 14 28 (0 , refl) {n} (degree 15 n)
      (pos n , refl , sym (pinchMultiple-class 15 n (idfun∙ _)))

    scaled-post : (m : ℕ) (a : F) → ∣ degree 15 m ∘∙ α ∣₂ ≡ ∣ a ∣₂ →
      (w : fst A) → Σ[ k ∈ ℕ ] pos k ℤ[ Stable ]· product ≡ fst (π'∘∙Hom 29 a) w
    scaled-post m a p w = m · k , multiply Stable product m k
      ∙ cong (pos m ℤ[ Stable ]·_) (sym (homPresℤ· post Z.generator (pos k))
        ∙ cong (fst post) (Z.generates w)) ∙ sym (target m (fst post w)) ∙ compare w
      where
      k : ℕ
      k = fst (invEq (fst e) w)
      compare : (v : fst A) → fst (π'∘∙Hom 29 (degree 15 m)) (fst post v)
        ≡ fst (π'∘∙Hom 29 a) v
      compare = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (sym (∘∙-assoc (degree 15 m) α g)) ∙ cong (ST.map (_∘∙ g)) p

  module Mark (b : G) (r : ∣ b ∣₂ ≡ β) (y : fst Stable) (t : Toda.Bracket.Member α d b y) where
    module Express (a : F) (h : G) (m n : ℕ) (p : ∣ degree 15 m ∘∙ α ∣₂ ≡ ∣ a ∣₂)
      (q : pos n ℤ[ R ]· β ≡ ∣ h ∣₂) where
      module Coset = TodaCoset.For a d h using (difference; pre)
      module Shift = Natural.Pre α d b (degree 28 n) using (class-map; member)
      module Left = Natural.Post (degree 15 m) α d h using (member)
      j = m · n
      abstract
        scalar : (v : fst Stable) → Shift.class-map v ≡ pos n ℤ[ Stable ]· v
        scalar = ST.elim (λ _ → ST.isSetPathImplicit) (ordinary-source-degree 28 n)

        member : Toda.Bracket.Member a d h (pos j ℤ[ Stable ]· y)
        member = subst (Toda.Bracket.Member a d h) (target m (Shift.class-map y)
          ∙ cong (pos m ℤ[ Stable ]·_) (scalar y) ∙ sym (multiply Stable y m n))
          (Variation.SameLeftClass.member (degree 15 m ∘∙ α) a d h p _
            (Left.member _ (Natural.SameRightClass.member α d (b ∘∙ degree 28 n) h
              (source-degree 28 n b ∙ cong (pos n ℤ[ R ]·_) r ∙ q) _ (Shift.member y t))))

        span : (x : fst Stable) → Toda.Bracket.Member a d h x → Spans y x
        span x z = T.map (λ { (v , w , eq) → let k , e = scaled-post m a p w in
          j , k , cong ((pos j ℤ[ Stable ]· y) U.·_) e ∙ sym (U.·IdL _)
          ∙ cong (U._· _) (sym (cong (fst Coset.pre) (isContr→isProp (fourth 10) v (1π' 20))
            ∙ pres1 (snd Coset.pre))) ∙ eq }) (Coset.difference (_ , member) (_ , z))

    abstract
      all : (x : fst Stable) → Letters x → Spans y x
      all x = T.rec T.squash₁ (λ { (a , h , u , v , z) →
        let m , p = alpha a u
            n , q = beta ∣ h ∣₂ v
        in Express.span a h m n p q x z })

Marked : fst Stable → Type₀
Marked y = T.∥ Σ[ b ∈ G ] (∣ b ∣₂ ≡ β) × Toda.Bracket.Member α d b y ∥₁

abstract
  exists : T.∥ Σ[ y ∈ fst Stable ] Marked y ∥₁
  exists = choose β refl
    where
    choose : (w : fst R) → w ≡ β → T.∥ Σ[ y ∈ fst Stable ] Marked y ∥₁
    choose = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) λ b r →
      T.map (λ { (y , t) → y , T.∣ b , r , t ∣₁ })
        (Toda.Bracket.from-null-classes α d b (source-degree 18 3 α ∙ B.three 11)
          (triple ∣ b ∣₂ ∙ cong (pos 3 ℤ[ R ]·_) r ∙ right))

  span : (y : fst Stable) → Marked y → (x : fst Eval.G) → Spans y (fst Eval.E x)
  span y m x = T.rec T.squash₁ (λ { (b , r , t) → Mark.all b r y t _ (letters x) }) m

  vanishes : product ≡ U.1g → Marked U.1g → (x : fst Eval.G) → fst Eval.E x ≡ U.1g
  vanishes p q x = T.rec (U.is-set _ _) (λ { (j , k , t) → sym t
    ∙ cong₂ U._·_ (rUnitℤ· Stable (pos j))
      (cong (pos k ℤ[ Stable ]·_) p ∙ rUnitℤ· Stable (pos k))
    ∙ U.·IdR _ }) (span U.1g q x)
