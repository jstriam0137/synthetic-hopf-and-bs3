{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicBridge where

-- The two-cell circle bundle over J₂(S²) has a Moore pair of
-- incidence 2 and one top cell in degree 5. At any odd prime its
-- top quotient gives the required comparison with S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso; isOfHLevel; isOfHLevelPlus)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; +-comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import TorusSmallRestriction using (BT)
open import StemSeven.MooreJamesCell using (b)
open import StemSeven.WordBundle using (Rstage; bottom; read; connected)
open import StemSeven.EnhancedChain using (enhanced)
open import StemSeven.CellChain using (chain)
open import StemSeven.TwoCells using (Two)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.PairCollapse using (inc; module Under)
open import NineIncidence using (module Stages)
open import ThirdCubicInvariant using (James; Agreement)
open import MultipleLift using (Divides; module By)
open import MooreUnitLayers using (DegreeOf)
open import PrimeCofibreTransfer using (Comparison)
import StemSeven.InitialDegree as Initial
import ThirdCubicFibre as C
import MooreUnitLayers as L
import CofibreAcyclic
import DivisibleExtension
open import ThreeByThree using (Reflects)
open import RelativeMultiple using (Divisible; Killed)

Model : Type₀
Model = Σ[ a ∈ (S₊ 3 → S₊ 3) ] Σ[ d ∈ (S₊ 4 → P.cofib a) ]
  Σ[ e ∈ P.cofib d ≃ Rstage 2 ] DegreeOf 2 a 2

abstract
  models : T.∥ Model ∥₁
  models =
    T.rec {A = Two 2 (S₊ 3) (Rstage 2)} {P = T.∥ Model ∥₁} T.squash₁ (λ { (a3 , a4 , e2 , r4 , p4) →
    T.rec {A = Two 4 (P.cofib a4) (Rstage 3)} {P = T.∥ Model ∥₁} T.squash₁ (λ { (a5 , a6 , e3 , r6 , p6) →
    T.rec {A = Two 6 (P.cofib a6) (Rstage 4)} {P = T.∥ Model ∥₁} T.squash₁ (λ { (a7 , a8 , e4 , r8 , p8) →
    T.map {A = Two 8 (P.cofib a8) (Rstage 5)} {B = Model} (λ { (a9 , a10 , e5 , r , p) →
      let u = enhanced (chain a3 a4 a5 a6 a7 a8 a9 a10 r p (read ∘ fst e5)
            (isConnectedComp read (fst e5) 12 connected (isEquiv→isConnected _ (snd e5) 12)))
            r4 p4 r6 p6 r8 p8
      in a3 , a4 , e2 , Initial.On.pointed u
      }) (Stages.step 4 e4) }) (Stages.step 3 e3) }) (Stages.step 2 e2) }) (Stages.step 1 bottom)

record Bridge (h : James) : Type₁ where
  constructor bridge
  module F = π'LES h
  field
    X : Pointed₀
    q : X →∙ S₊∙ 5
    k : X →∙ F.fib
    to-sphere : (n : ℕ) → Divides 3 (π'∘∙Hom (3 + n) q)
    to-fibre : (n r : ℕ) → r + (4 + n) ≡ 16 → Divides 3 (π'∘∙Hom (3 + n) k)
    onto : isSurjective (compGroupHom (π'∘∙Hom 4 k) (F.fib→A 4))

-- The next degree also needs divisibility of the target. Keep the
-- lower comparison available independently of those inputs.
record Extended (h : James) : Type₁ where
  constructor extend
  module F = π'LES h
  field
    basic : Bridge h
  open Bridge basic using (q; k; X)
  field
    to-fibre₁₇ : Divides 3 (π'∘∙Hom 16 k)
    reflect-q : (n : ℕ) → Killed 6 (π'Gr (4 + n) (S₊∙ 5)) → Reflects 3 (π'∘∙Hom (3 + n) q)
    raises : Divisible 3 (π'Gr 16 X) → Reflects 3 (π'∘∙Hom 15 k) → Divisible 3 (π'Gr 16 F.fib)

record Higher (h : James) : Type₁ where
  constructor higher
  field
    extended : Extended h
  open Bridge (Extended.basic extended) using (k)
  field
    to-fibre₁₈ : Divides 3 (π'∘∙Hom 17 k)
    to-fibre₁₉ : Divides 3 (π'∘∙Hom 18 k)
    to-fibre₂₀ : Divides 3 (π'∘∙Hom 19 k)

private
  abstract
    zero : (k : ℕ) → isContr (π' (4 + k) BT)
    zero k = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr (3 + k) BT))
      (S.isContr→isContrSetTrunc (hLevΩ+ {A = BT} 0 (4 + k)
        (subst (λ j → isOfHLevel j (typ BT)) (+-comm k 4 ∙ sym (+-zero (4 + k)))
          (isOfHLevelPlus k (Tr.isOfHLevelTrunc 4)))))

    compose : (n : ℕ) {A B D : Pointed₀} (f : A →∙ B) (g : B →∙ D) →
      Divides 3 (π'∘∙Hom n f) → Divides 3 (π'∘∙Hom n g) → Divides 3 (π'∘∙Hom n (g ∘∙ f))
    compose n f g u v = By.identify 3 (compGroupHom (π'∘∙Hom n f) (π'∘∙Hom n g))
      (π'∘∙Hom n (g ∘∙ f)) (S.elim (λ _ → S.isSetPathImplicit) λ x →
        cong S.∣_∣₂ (sym (∘∙-assoc g f x))) (By.compose 3 (π'∘∙Hom n f) (π'∘∙Hom n g) u v)

  module At (m : Model) where
    a = fst m
    d = fst (snd m)
    e = fst (snd (snd m))
    degree = snd (snd (snd m))
    X = P.cofib∙ d
    z = fst e (pt X)
    Y : Pointed₀
    Y = C.M , fst z
    classify : Y →∙ BT
    classify = b ∘ C.read , sym (snd z)
    module R = π'LES classify
    flip : Rstage 2 → typ R.fib
    flip z = fst z , sym (snd z)
    u : X →∙ R.fib
    u = flip ∘ fst e , refl
    v : R.fib →∙ Y
    v = fst , refl
    proj = v ∘∙ u
    q : X →∙ S₊∙ 5
    q = fst (Under.sphere d) ∘ inc (inc d) , refl

    abstract
      ix : isConnected 4 (typ X)
      ix = isConnectedFun→isConnected 4 (isConnectedFunCancel (inc d) (λ _ → tt) 3
        (inrConnected 3 (λ _ → tt) d
          (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 (sphereConnected 4))))
        (isConnected→isConnectedFun 4 (isConnectedCofib 2 (isConnectedFunCancel' a (λ _ → tt) 3
          (isConnected→isConnectedFun 4 (sphereConnected 3))
          (isConnected→isConnectedFun 3 (isConnectedSubtr 3 1 (sphereConnected 3)))))))

      compare : Comparison 3 (fst q)
      compare = L.By.combine 3 (inc (inc d)) (fst (Under.sphere d))
        (λ A t n → CofibreAcyclic.Along.Maps.collapse (inc d) (EM A n)
          (L.By.moore 3 1 2 a degree (inverse 3 2 2 1 refl) A t n))
        (L.By.change 3 (Under.sphere d))

      connected-q : isConnected 4 (typ (π'LES.fib q))
      connected-q = isConnectedFunCancel' (fst q) (λ _ → tt) 4
        (isConnected→isConnectedFun 5 (isConnectedSubtr 5 1 (sphereConnected 5)))
        (isConnected→isConnectedFun 4 ix) (pt (S₊∙ 5))

      right : (n : ℕ) → Divides 3 (π'∘∙Hom (3 + n) q)
      right n = PrimeCofibreTransfer.On.divide 3 n q
        (isConnectedSubtr 3 3 (sphereConnected 5)) connected-q compare

      reflect : (n : ℕ) → Killed 6 (π'Gr (4 + n) (S₊∙ 5)) → Reflects 3 (π'∘∙Hom (3 + n) q)
      reflect n = PrimeCofibreTransfer.On.Back.reflect 3 n q
        (isConnectedSubtr 3 3 (sphereConnected 5)) connected-q compare 2 (inverse 3 2 2 1 refl)

      strong : (n : ℕ) → isConnectedFun n (fst u)
      strong n = isConnectedComp flip (fst e) n
        (isEquiv→isConnected flip (isoToIsEquiv (iso flip (λ w → fst w , sym (snd w))
          (λ _ → refl) (λ _ → refl))) n) (isEquiv→isConnected _ (snd e) n)

      forward : (n : ℕ) → isSurjective (R.fib→A (3 + n))
      forward n x = R.Ker-A→B⊂Im-fib→A (3 + n) x (isContr→isProp (zero n) _ _)

      first : (n : ℕ) → Divides 3 (π'∘∙Hom (3 + n) proj)
      first n = compose (3 + n) u v
        (By.equivalence 3 (BijectionIsoToGroupEquiv (bijIso (π'∘∙Hom (3 + n) u)
          (post-injective (3 + n) u (strong _)) (post-surjective (3 + n) u (strong _)))))
        (By.equivalence 3 (BijectionIsoToGroupEquiv (bijIso (R.fib→A (3 + n)) inject (forward n))))
        where
        inject : isInjective (R.fib→A (3 + n))
        inject x z = T.rec (S.squash₂ _ _) (λ { (w , t) → sym t
          ∙ cong (fst (R.B→fib (3 + n))) (isContr→isProp (zero (suc n)) w _)
          ∙ IsGroupHom.pres1 (snd (R.B→fib (3 + n))) }) (R.Ker-fib→A⊂Im-B→fib (3 + n) x z)

      onto : (n : ℕ) → isSurjective (π'∘∙Hom (3 + n) proj)
      onto n x = T.rec T.squash₁ (λ { (w , t) → T.map
        (λ { (y , r) → y , assoc y ∙ cong (fst (R.fib→A (3 + n))) r ∙ t })
        (post-surjective (3 + n) u (strong _) w) }) (forward n x)
        where
        assoc : (y : π' (4 + n) X) → fst (π'∘∙Hom (3 + n) proj) y ≡ fst (R.fib→A (3 + n)) (fst (π'∘∙Hom (3 + n) u) y)
        assoc = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (∘∙-assoc v u g)

    module Into (h : James) (a : Agreement h) (s : C.Over h) where
      module J = C.At h a s
      module F = J.F
      module Chosen (p : J.i (pt Y) ≡ pt F.fib) where
        module K = J.Mark (pt Y) p
        k = K.j ∘∙ proj
        g : Y →∙ Ω (S₊∙ 3)
        g = (fst , refl) ∘∙ K.j
        abstract
          left : (n r : ℕ) → r + (4 + n) ≡ 16 → Divides 3 (π'∘∙Hom (3 + n) k)
          left n r e = compose (3 + n) proj K.j (first n) (K.divides n r e)

          cover : isSurjective (compGroupHom (π'∘∙Hom 4 k) (F.fib→A 4))
          cover x = T.rec T.squash₁ (λ { (w , t) → T.map
            (λ { (y , r) → y , assoc y ∙ cong (fst (π'∘∙Hom 4 g)) r ∙ t })
            (onto 1 w) }) (post-surjective 4 g C.connected x)
            where
            assoc : (y : π' 5 X) → fst (F.fib→A 4) (fst (π'∘∙Hom 4 k) y) ≡
              fst (π'∘∙Hom 4 g) (fst (π'∘∙Hom 4 proj) y)
            assoc = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂
              (cong ((fst , refl) ∘∙_) (∘∙-assoc K.j proj f) ∙ sym (∘∙-assoc (fst , refl) K.j (proj ∘∙ f)))

          left₁₇ : Divides 3 (π'∘∙Hom 16 k)
          left₁₇ = compose 16 proj K.j (first 13) (K.divides-through 13 0 refl)

          promote : Divisible 3 (π'Gr 16 X) → Reflects 3 (π'∘∙Hom 15 k) →
            Divisible 3 (π'Gr 16 F.fib)
          promote div test = K.upgrade (DivisibleExtension.quotient 3 (π'∘∙Hom 16 proj) (onto 13) div)
            (DivisibleExtension.reflect 3 (π'∘∙Hom 15 proj) (π'∘∙Hom 15 K.j) (first 12)
              (λ x t p → test x t (assoc x ∙ p)))
            where
            assoc : (x : π' 16 X) → fst (π'∘∙Hom 15 k) x ≡
              fst (π'∘∙Hom 15 K.j) (fst (π'∘∙Hom 15 proj) x)
            assoc = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (∘∙-assoc K.j proj g)

        result : Higher h
        result = higher (extend (bridge X q k right left cover) left₁₇ reflect promote)
          (compose 17 proj K.j (first 14) (K.divides-full 14 1 refl))
          (compose 18 proj K.j (first 15) (K.divides-full 15 0 refl))
          (compose 19 proj K.j (first 16) (K.divides₂₀ 16 0 refl))

      build : T.∥ Higher h ∥₁
      build = Tr.rec T.squash₁ (λ p → T.∣ Chosen.result p ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 1 J.simple) (J.i (pt Y)) (pt F.fib)))

abstract
  through-nineteen : (h : James) → Agreement h → T.∥ Higher h ∥₁
  through-nineteen h a = T.rec T.squash₁ (λ m → T.rec T.squash₁ (At.Into.build m h a) (C.section h)) models

  extended : (h : James) → Agreement h → T.∥ Extended h ∥₁
  extended h a = T.map Higher.extended (through-nineteen h a)

  exists : (h : James) → Agreement h → T.∥ Bridge h ∥₁
  exists h a = T.map Extended.basic (extended h a)

-- The next stem uses the actual projection from the circle
-- bundle, including its surjectivity on all positive higher groups.
module ModelAt = At
