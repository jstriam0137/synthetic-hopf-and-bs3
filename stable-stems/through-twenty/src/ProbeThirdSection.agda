{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeThirdSection where

-- Select the degree-53 coefficient modulo the kernel of Sq²
-- after restriction. Equality of two restricted classes is tested
-- before restriction, modulo the line of the integral equation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module BinaryQuotientSection where
  -- Picking representatives modulo the preimage of a binary line.
  -- Only the source and middle group need ordered finite coordinates.
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open IsGroupHom

  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete)
  open import FiniteBinaryRetraction using (Codes)
  import FiniteBinaryRetraction as Finite

  import Cubical.Data.Empty

  module Along (A B C : AbGroup ℓ-zero) (q : AbGroupHom A B) (r : AbGroupHom B C)
    (two : (z : fst C) → let module D = AbGroupStr (snd C) in z D.+ z ≡ D.0g)
    (u : fst B) (vanish : isInKer r u)
    (line : (z : fst B) → isInKer r z →
      T.∥ (z ≡ AbGroupStr.0g (snd B)) ⊎ (z ≡ u) ∥₁)
    (c : Codes (fst A)) (d : Discrete (fst B)) where
    module U = AbGroupStr (snd A)
    module V = AbGroupStr (snd B)
    module W = AbGroupStr (snd C)
    f = compGroupHom q r
    private
      kernel : (z : fst B) → Dec (isInKer r z)
      kernel z with d z V.0g | d z u
      ... | yes p | _ = yes (cong (fst r) p ∙ pres1 (snd r))
      ... | _ | yes p = yes (cong (fst r) p ∙ vanish)
      ... | no a | no b = no (λ p → T.rec Cubical.Data.Empty.isProp⊥
        (λ where (inl e) → a e ; (inr e) → b e) (line z p))

      dec : (x y : fst A) → Dec (fst f x ≡ fst f y)
      dec x y with kernel (fst q x V.+ fst q y)
      ... | yes p = yes (sym (W.+IdR a) ∙ cong (a W.+_) (sym (two b))
        ∙ W.+Assoc a b b ∙ cong (W._+ b) (sym (pres· (snd r) (fst q x) (fst q y)) ∙ p)
        ∙ W.+IdL b)
        where
        a = fst f x
        b = fst f y
      ... | no n = no (λ p → n (pres· (snd r) (fst q x) (fst q y)
        ∙ cong (W._+ fst f y) p ∙ two (fst f y)))
      module R = Finite.Section c (fst f) dec using (module IntoSet; normal; reads)
    open R public using (normal; reads)
    open R.IntoSet W.is-set public using (same; stable)
    abstract
      change : (x : fst A) → isInKer f (x U.+ normal x)
      change x = pres· (snd f) x (normal x) ∙ cong (fst f x W.+_) (reads x) ∙ two (fst f x)
      fixed : (x y : fst A) → normal x ≡ x → normal y ≡ y → isInKer f (x U.+ y) → x ≡ y
      fixed x y p t e = sym p ∙ same x y (sym (W.+IdR a) ∙ cong (a W.+_) (sym (two b))
        ∙ W.+Assoc a b b ∙ cong (W._+ b) (sym (pres· (snd f) x y) ∙ e) ∙ W.+IdL b) ∙ t
        where
        a : fst C
        a = fst f x
        b : fst C
        b = fst f y

private module ProbeFiniteCoordinates where
  -- The free classes in the two degrees around Sq² admit explicit
  -- finite coordinates. Only equality needs to be decided in degree 55.

  open import Cubical.Data.Sigma using (Σ-syntax; Σ≡Prop)
  open import FiniteBinaryRetraction using (Codes; Bits; Shape; bit; stop; pair; retract; product)

  private module ProjectiveFiniteCoordinates where
    -- Iterating the two Gysin sequences gives ordered finite coordinates
    -- for the even cohomology of CP∞ and of CP∞ × CP∞.
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; _+ₕ_; coHom≅coHomRed)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
    open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
    open import TowerProbeBase using (module I; B; module L)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Algebra.Group.Instances.IntMod using (Bool≅ℤGroup/2)
    import ComplexProjectiveGysin as Single
    import ProbePairGysin as Pair

    even : ℕ → ℕ
    even zero = zero
    even (suc n) = 2 + even n

    private
      abstract
        base : (Y : Pointed₀) → isConnected 3 (typ Y) → Codes (coHom 0 ℤ/2 (typ Y))
        base Y c = retract raw d (λ x → value x , right x)
          where
          raw : Codes (Fin 2)
          raw = bit , Iso.fun (fst Bool≅ℤGroup/2) , λ z →
            Iso.inv (fst Bool≅ℤGroup/2) z , Iso.sec (fst Bool≅ℤGroup/2) z
          d : Fin 2 → coHom 0 ℤ/2 (typ Y)
          d b = ∣ (λ _ → b) ∣₂
          value : coHom 0 ℤ/2 (typ Y) → Fin 2
          value = ST.rec (hLevelEM ℤ/2 0) (λ f → f (pt Y))
          right : (x : coHom 0 ℤ/2 (typ Y)) → d (value x) ≡ x
          right = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
            (cong fst (isConnected→∙ {A = Y} {B = Fin 2 , f (pt Y)} 2 0
              (isConnectedSubtr 2 1 c) (hLevelEM ℤ/2 0) (const∙ _ _) (f , refl)))

        divide : (n : ℕ) (x : Single.H (2 + n)) → Σ[ y ∈ Single.H n ] fst (Single.In.step n) y ≡ x
        divide n x = T.rec (λ { (a , p) (b , q) → Σ≡Prop (λ _ → squash₂ _ _)
            (isInjective→isMono (Single.In.step n) (Single.In.ker n) (p ∙ sym q)) })
          (λ t → t) (Single.In.onto n x)

        connected : isConnected 3 (typ B)
        connected = connected-sigma {A = typ I.Z} {B = λ _ → typ I.Z} 3
          (isConnectedKn 1) (λ _ → isConnectedKn 1)

        inverse : (n k : ℕ) (u : fst (H (L.U k) (k + n))) →
          fst (L.rise k n) (fst (L.descend k n) u) ≡ u
        inverse n zero u = refl
        inverse n (suc k) u = cong (fst (L.S.up k n {A = L.U k}))
          (inverse n k (fst (L.S.down k n {A = L.U k}) u)) ∙ L.S.up-down k n {A = L.U k} u

    abstract
      line : (k : ℕ) → Codes (Single.H (even k))
      line zero = base I.Z (isConnectedKn 1)
      line (suc k) = retract (line k) (fst (Single.In.step (even k))) (divide (even k))

      square : (k : ℕ) → Codes (Pair.H (even k))
      square zero = base B connected
      square (suc k) = retract (product (square k) (line (suc k)))
        (λ { (a , b) → fst (Pair.In.step (even k)) a +ₕ Pair.pull (2 + even k) b })
        (λ x → (fst (Pair.In.split (even k) x) , Pair.fst-coord (2 + even k) x) ,
          sym (snd (Pair.In.split (even k) x)))

      suspended : (k n : ℕ) → Codes (fst (H (L.U k) (k + (2 + even n))))
      suspended k n = let e = fst (coHom≅coHomRed (suc (even n)) ℤ/2 B) in retract (retract (square (suc n)) (fst e)
        (λ x → invEq e x , secEq e x)) (fst (L.rise k (2 + even n)))
        (λ x → fst (L.descend k (2 + even n)) x , inverse (2 + even n) k x)

  private module SteenrodFiniteCoordinates where
    -- Constructive finiteness of the stable range from the same
    -- admissible words as the data-valued induction principle.
    open import Cubical.Data.List.Base using ([]; _∷_; List)
    open import BinaryFrames using (Two)
    import ProbeDecoder
    import SteenrodDataInduction as Ind

    module Decoder (V : AbGroup ℓ-zero) (two : Two V) where
      open ProbeDecoder.At V two using (Entry; decode; scale)
      module A = AbGroupStr (snd V)

      slots : List Entry → Shape
      slots [] = stop
      slots (_ ∷ l) = pair bit (slots l)
      value : (l : List Entry) → Bits (slots l) → fst V
      value [] tt = A.0g
      value ((x , _) ∷ l) (i , t) = scale x i A.+ value l t
      read : (l : List Entry) → fst V → Bits (slots l)
      read [] x = tt
      read ((_ , c) ∷ l) x = fst c x , read l x
      abstract
        works : (l : List Entry) (x : fst V) → value l (read l x) ≡ fst (decode l) x
        works [] x = refl
        works ((u , c) ∷ l) x = cong (scale u (fst c x) A.+_) (works l x)

        codes : Σ[ l ∈ List Entry ] ((x : fst V) → fst (decode l) x ≡ x) → Codes (fst V)
        codes (l , h) = slots l , value l , λ x → read l x , works l x ∙ h x

    abstract
      stable : (n k : ℕ) → k < suc n → Ind.Checked k →
        Codes (fst (H (K (suc n)) (suc (n + k))))
      stable n k bound good = Decoder.codes _ (At.red-two (K (suc n)) (suc (n + k)))
        (Ind.In.decoder n k bound good)

  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
  open import ProbeComparisonProduct using (_∧c_; module Split)
  import ProbeComparisonRange as Range
  open import TowerProbe using (G; P)
  module Proj = ProjectiveFiniteCoordinates using (suspended)
  module Sq = SteenrodFiniteCoordinates using (stable)

  module Over (d : ℕ) (bound : 2 + d ≤ 82) where
    abstract
      combine : (A B : Pointed₀) → isConnected 42 (typ A) → isConnected 42 (typ B) →
        Codes (fst (H A d)) → Codes (fst (H B d)) → Codes (fst (H (Product∙ A B) d))
      combine A B a b h k = retract (product h k)
        (λ { (x , y) → coHomFun∙ d S.p x +ₕ∙ coHomFun∙ d S.q y })
        (λ z → (coHomFun∙ d S.l z , coHomFun∙ d S.r z) , sym (S.combine z))
        where
        module S = Split d bound {A} {B} a b

      coordinates : Codes (fst (H P d)) → Codes (fst (H (K 51) d)) → Codes (fst (H (K 48) d)) →
        Codes (fst (H G d))
      coordinates a b c = combine P (Product∙ (K 51) (K 48)) (isConnectedSubtr 42 4 (Range.pair 43))
        (s ∧c t) a (combine (K 51) (K 48) s t b c)
        where
        s : isConnected 42 (typ (K 51))
        s = isConnectedSubtr 42 10 (isConnectedEM 51)
        t : isConnected 42 (typ (K 48))
        t = isConnectedSubtr 42 7 (isConnectedEM 48)

  abstract
    domain : Codes (fst (H G 53))
    domain = Over.coordinates 53 (27 , refl) (Proj.suspended 43 4)
      (Sq.stable 50 2 (48 , refl) ((tt , refl , refl) , tt))
      (Sq.stable 47 5 (42 , refl) ((tt , refl , refl) , (tt , refl , refl) , tt))

    target : Codes (fst (H G 55))
    target = Over.coordinates 55 (25 , refl) (Proj.suspended 43 5)
      (Sq.stable 50 4 (46 , refl) ((tt , refl , refl) , (tt , refl , refl) , tt))
      (Sq.stable 47 7 (40 , refl) ((tt , refl , refl) , (tt , refl , refl) , (tt , refl , refl) , (tt , refl , refl) , tt))

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺Hom)
open IsGroupHom

open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import FiniteBinaryRetraction using (discrete)
import FiniteBinaryRetraction as Finite
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import TowerProbeEquations using (target; module I; module C; module From)
open import ProbeTargetCover using (connected; h)
open import TowerProbe using (G)
open import TowerProbeFibres using (p)
open import TowerProbeRange using (source)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import ChosenProbe using (c; reads)
open import PointwiseProbeNull using (module P)
import ProbeLowTarget
import TowerProbeRange
import ProbePlusComparison
import ProbeRestriction
import StableFiberPullback
private module Bits = ProbeFiniteCoordinates using (domain; target)

open P using (U⁺; project)
private
  open From c using (to-G; f; p₀; equations)
  module A = StableFiberPullback.At.Range 40 f source (isConnectedSubtr 43 13 connected) ℤ/2 55 (26 , refl)
    using (from-target)
  module F = Functor ℤ/2 55 using (compose)
  module V = ProbePlusComparison.On.At (c , reads) 55 5 refl (26 , refl) using (ker)
  E = fst (TowerProbeRange.In.e 55 (5 , refl))
  pull = coHomFun∙ {G = ℤ/2} 55 equations
  abstract
    cancel : (x y : fst (H G 55)) → fst E x ≡ fst E y → x ≡ y
    cancel x y h = sym (retEq E x) ∙ cong (invEq E) h ∙ retEq E y

    value : pull ∣ h ∣₂ ≡ C.h
    value = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl) ∙ reads

    low : coHomFun∙ 55 project C.h ≡ 0ₕ∙ 55
    low = sym (F.compose P.d to-G C.h)
      ∙ cong (coHomFun∙ 55 P.d) (ProbeRestriction.On.low c reads)
      ∙ pres1 (snd (coHomHom∙ 55 P.d))

abstract
  line : (z : fst (H G 55)) → coHomFun∙ 55 project z ≡ 0ₕ∙ 55 →
    T.∥ (z ≡ 0ₕ∙ 55) ⊎ (z ≡ C.h) ∥₁
  line z e = T.rec T.squash₁ (λ { (v , t) → from v (cancel _ z (F.compose p equations v ∙ t)) })
    (A.from-target _ (F.compose p₀ p z ∙ V.ker z e))
    where
    from : (v : fst (H target 55)) → pull v ≡ z → T.∥ (z ≡ 0ₕ∙ 55) ⊎ (z ≡ C.h) ∥₁
    from v t = T.map (λ where
      (inl a) → inl (sym t ∙ cong pull a ∙ pres1 (snd (coHomHom∙ 55 equations)))
      (inr a) → inr (sym t ∙ cong pull a ∙ value)) (ProbeLowTarget.span v)

open BinaryQuotientSection.Along (H G 53) (H G 55) (H U⁺ 55)
  (SqRed⁺Hom 53 2) (coHomHom∙ 55 project) (At.red-two U⁺ 55)
  C.h low line Bits.domain (discrete Bits.target)
  public using (normal; stable; change; fixed)
