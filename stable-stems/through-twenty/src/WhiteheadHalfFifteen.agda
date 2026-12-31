{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadHalfFifteen where

-- The octonionic product gives an explicit half of [ι₁₅, ι₁₅].

open import Cubical.Foundations.Prelude

private module DoubleHopfFactors where
  -- A repeated deviation is a composite. First descend the first
  -- three variables, then apply the same procedure to the universal
  -- loop on that sphere. No choice of generators or orientations enters.

  open import Cubical.Foundations.Pointed using (_→∙_)
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; σS; σS∙)
  open import Cubical.HITs.Susp using (toΩ→fromSusp; merid; north; south)
  open import Cubical.HITs.Sn.Multiplication using (_⌣S_; IdL⌣S)
  open import DeviationInterchange using (δ; δ-L; δ-R; δ-unit)
  import DoubleHopfDeviation
  import ReducedCupFactors

  module On (n : ℕ) where
    private module O = DoubleHopfDeviation.On n using (A; B; C; d; o)
    open O using (A; B; C; o; d)
    m = d + d
    t = m + d
    M = S₊∙ (suc t)
    Z = S₊∙ (suc (m + m))
    private
      K = ptSn (suc t) ≡ ptSn (suc t)
      module P = ReducedCupFactors.For (ptSn (suc t)) using (module Four)
      τ : A → A → A → K
      τ a b c = σS ((a ⌣S b) ⌣S c)

    module With (μ : A → A → A) (unit-l : (a : A) → μ o a ≡ a) (unit-r : (a : A) → μ a o ≡ a) where
      private
        U : A → A → A → A → K
        U a b c e = δ (τ a b c) (τ a b e) (τ a b (μ c e))
        abstract
          U₁ : (e b c : A) → U o b c e ≡ refl
          U₁ e b c = δ-unit (σS∙ {n = t}) σS∙ σS∙
          U₂ : (a b c : A) → U a b c o ≡ refl
          U₂ a b c = δ-R (cong σS (IdL⌣S {n = m} {m = d} (a ⌣S b)) ∙ σS∙)
            (cong (τ a b) (unit-r c))
          U₃ : (a e c : A) → U a o c e ≡ refl
          U₃ a e c = δ-unit (z c) (z e) (z (μ c e))
            where
            z : (u : A) → τ a o u ≡ refl
            z u = cong (λ w → σS (w ⌣S u)) (IdL⌣S {n = d} {m = d} a) ∙ σS∙
          U₄ : (a e b : A) → U a b o e ≡ refl
          U₄ a e b = δ-L (cong σS (IdL⌣S {n = m} {m = d} (a ⌣S b)) ∙ σS∙)
            (cong (τ a b) (unit-l e))

          bottom : Σ[ k ∈ (C → K) ] ((a e b c : A) → k ((a ⌣S e) ⌣S (b ⌣S c)) ≡ U a b c e)
          bottom = P.Four.descend d (λ a e b c → U a b c e) U₁ U₂ U₃ U₄

      inner : Z →∙ M
      inner = toΩ→fromSusp {A = S₊∙ (m + m)} {B = M}
        (fst bottom , snd bottom o o o o ∙ U₁ o o o)

      module Given (D : A → A → A → ptSn (suc m) ≡ ptSn (suc m))
        (D₁ : (b c : A) → D o b c ≡ refl) (D₂ : (a c : A) → D a o c ≡ refl)
        (D₃ : (a b : A) → D a b o ≡ refl) where
        private
          module R = ReducedCupFactors.For (ptSn (suc m)) using (ext; triple)
          Y = S₊∙ (suc m)
          L = ptSn (suc m) ≡ ptSn (suc m)
          top = R.triple d D D₁ D₂ D₃
          point : fst top (ptSn t) ≡ refl
          point = snd top o o o ∙ D₁ o o

        outer : M →∙ Y
        outer = toΩ→fromSusp {A = S₊∙ t} {B = Y} (fst top , point)

        private
          abstract
            read : (a b c : A) → cong (fst outer) (τ a b c) ≡ D a b c
            read a b c = cong-∙ (fst outer) (merid ((a ⌣S b) ⌣S c)) (sym (merid (ptSn t)))
              ∙ cong₂ _∙_ (snd top a b c) (cong sym point) ∙ sym (rUnit _)

            at : (a b c e : A) → cong (fst outer) (U a b c e) ≡ δ (D a b c) (D a b e) (D a b (μ c e))
            at a b c e = cong-∙ (fst outer) (sym (τ a b c)) (τ a b (μ c e) ∙ sym (τ a b e))
              ∙ cong (sym (cong (fst outer) (τ a b c)) ∙_)
                  (cong-∙ (fst outer) (τ a b (μ c e)) (sym (τ a b e)))
              ∙ cong₃ δ (read a b c) (read a b e) (read a b (μ c e))

        abstract
          compare : (h : C → L) (base : h (ptSn (m + m)) ≡ refl)
            (readout : (a b c e : A) → h ((a ⌣S e) ⌣S (b ⌣S c)) ≡ δ (D a b c) (D a b e) (D a b (μ c e))) →
            (z : S₊ (suc (m + m))) → fst outer (fst inner z) ≡ fst (toΩ→fromSusp {A = S₊∙ (m + m)} {B = Y} (h , base)) z
          compare h base readout north = refl
          compare h base readout south = refl
          compare h base readout (merid z i) j = loop z j i
            where
            lhs : C → L
            lhs w = cong (fst outer) (fst bottom w)
            loop : (w : C) → lhs w ≡ h w
            loop = R.ext m m {f = lhs} {g = h} λ u v →
              R.ext d d {f = λ y → lhs (y ⌣S v)} {g = λ y → h (y ⌣S v)}
                (λ a e → R.ext d d {f = λ y → lhs ((a ⌣S e) ⌣S y)} {g = λ y → h ((a ⌣S e) ⌣S y)}
                  (λ b c → cong (cong (fst outer)) (snd bottom a e b c)
                    ∙ at a b c e ∙ sym (readout a b c e)) v) u

private module HopfHalfWhitehead where
  -- A multiplication on an odd sphere gives a half of the Whitehead
  -- square on its self-join. In loop coordinates the half is a repeated
  -- Hopf deviation. The two orders have opposite signs by the twist on
  -- Sᵈ ∧ Sᵈ and the absence of a sign on S²ᵈ ∧ S²ᵈ.
  open import Cubical.Foundations.GroupoidLaws using (rCancel)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; isSetℕ; +-comm)
  open import Cubical.HITs.Sn using (S₊; ptSn; σS; σ-invSphere; invSphere)
  open import Cubical.HITs.Susp using (merid)
  open import Cubical.HITs.Sn.Multiplication
    using (_⌣S_; -S^; comm⌣S; -S^·2; IdL⌣S)
  import DoubleHopfDeviation
  import ReducedCupFactors

  private
    abstract
      twist : (d : ℕ) (u v : S₊ d) → v ⌣S u ≡ -S^ (d · d) (u ⌣S v)
      twist d u v = comm⌣S v u
        ∙ cong (λ p → subst S₊ p (-S^ (d · d) (u ⌣S v)))
            (isSetℕ (d + d) (d + d) (+-comm d d) refl) ∙ transportRefl _

  module On (n k t : ℕ) where
    private module O = DoubleHopfDeviation.On n using (module With; A; B; C; d; o)
    open O using (A; B; C; o; d)
    m = d + d
    L = ptSn (suc m) ≡ ptSn (suc m)
    private
      module R = ReducedCupFactors.For (ptSn (suc m)) using (ext)
      f : A → A → L
      f a b = σS (a ⌣S b)

      abstract
        left : (b : A) → f o b ≡ refl
        left b = rCancel (merid (ptSn m))
        right : (a : A) → f a o ≡ refl
        right a = cong σS (IdL⌣S {n = d} {m = d} a) ∙ rCancel (merid (ptSn m))

    module With (odd : d · d ≡ suc (k + k)) (even : m · m ≡ t + t)
      (μ : A → A → A) (unit-l : (a : A) → μ o a ≡ a) (unit-r : (a : A) → μ a o ≡ a) where
      private
        module P = O.With.Both μ unit-l unit-r (ptSn (suc m)) f left right
          using (module Rev; D; D₁; D₂; D₃; F; F₁; cross; cross-term; factors; transpose)

        abstract
          flip : (a b : A) → f b a ≡ sym (f a b)
          flip a b = cong σS (twist d a b ∙ cong (λ l → -S^ l (a ⌣S b)) odd
            ∙ cong invSphere (-S^·2 k (a ⌣S b))) ∙ σ-invSphere _ (a ⌣S b)

          positive : (u v : B) → v ⌣S u ≡ u ⌣S v
          positive u v = twist m u v ∙ cong (λ l → -S^ l (u ⌣S v)) even ∙ -S^·2 t _

          sign : (a b c e : A) → P.Rev.F c e a b ≡ sym (P.F a b c e)
          sign a b c e = P.transpose flip c e a b ∙ cong sym
            (sym (snd P.factors c e a b) ∙ cong (fst P.factors) (positive (a ⌣S b) (c ⌣S e))
              ∙ snd P.factors a b c e)

      open P public using (D; D₁; D₂; D₃; F; cross)

      half : C → L
      half = fst P.cross

      private
        lhs rhs : B → B → L
        lhs u v = σS u ∙ (half (u ⌣S v) ∙ half (u ⌣S v)) ∙ σS v
        rhs u v = σS v ∙ σS u

        abstract
          read : (a b c e : A) → lhs (a ⌣S e) (b ⌣S c) ≡ rhs (a ⌣S e) (b ⌣S c)
          read a b c e = cong (λ z → f a e ∙ z ∙ f b c)
            (cong₂ _∙_ (snd P.cross a b c e) (snd P.cross a b c e ∙ cong sym (sym (sign a b c e))))
            ∙ P.cross-term a b c e

      abstract
        pointed : half (ptSn (m + m)) ≡ refl
        pointed = snd P.cross o o o o ∙ P.F₁ o o o

        twice : (u v : B) → σS u ∙ (half (u ⌣S v) ∙ half (u ⌣S v)) ∙ σS v ≡ σS v ∙ σS u
        twice u v = R.ext d d {f = λ z → lhs z v} {g = λ z → rhs z v}
          (λ a e → R.ext d d {f = lhs (a ⌣S e)} {g = rhs (a ⌣S e)}
            (λ b c → read a b c e) v) u

private module WhiteheadLoopRead where
  -- Compare the loop formula for a half with Cubical's actual Whitehead
  -- product, keeping the sphere orientations at both ends of the join.
  open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; cong-∙)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Pointed using (_→∙_; idfun∙)
  open import Cubical.Foundations.Path using (compPathR→PathP)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; σS)
  open import Cubical.HITs.Sn.Multiplication using (_⌣S_; IsoSphereJoin; join→Sphere; sphere→Join)
  open import Cubical.HITs.Susp using (toΩ→fromSusp; merid)
  open import Cubical.HITs.Join using (join; inl; inr; push)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω→)
  open import Cubical.Homotopy.Whitehead using ([_∣_]; [_∣_]-pre)
  open import Cubical.Homotopy.Group.Base using (π'Gr; ∙Π)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import JoinCompositionClass using (mark-path)

  module At (r : ℕ) where
    m = suc (suc r)
    B = S₊ m
    C = S₊ (m + m)
    Y = S₊∙ (suc m)
    Z = S₊∙ (suc (m + m))
    G = π'Gr (m + m) Y
    L = ptSn (suc m) ≡ ptSn (suc m)
    square : Z →∙ Y
    square = [_∣_] {n = m} {m = m} (idfun∙ Y) (idfun∙ Y)

    module For (h : C → L) (base : h (ptSn (m + m)) ≡ refl)
      (double : (u v : B) → σS u ∙ (h (u ⌣S v) ∙ h (u ⌣S v)) ∙ σS v ≡ σS v ∙ σS u) where

      representative : Z →∙ Y
      representative = toΩ→fromSusp {A = S₊∙ (m + m)} {B = Y} (h , base)

      value : fst G
      value = ST.∣ representative ∣₂

      private
        module U = GroupStr (snd G)
        p : Z →∙ Y
        p = ∙Π representative representative
        pre : join B B → S₊ (suc m)
        pre = fst ([_∣_]-pre {n = m} {m = m} (idfun∙ Y) (idfun∙ Y))

        abstract
          read : (z : C) → fst (Ω→ representative) (σS z) ≡ h z
          read z = sym (rUnit _) ∙ cong-∙ (fst representative) (merid z) (sym (merid (ptSn (m + m))))
            ∙ cong (h z ∙_) (cong sym base) ∙ sym (rUnit _)

          middle : (z : C) → cong (fst p) (σS z) ≡ h z ∙ h z
          middle z = cong-∙ (fst p) (merid z) (sym (merid (ptSn (m + m))))
            ∙ cong₂ _∙_ (cong₂ _∙_ (read z) (read z))
              (cong sym (cong₂ _∙_ (read _ ∙ base) (read _ ∙ base) ∙ sym (rUnit refl)))
            ∙ sym (rUnit _)

          agree : (j : join B B) → pre j ≡ fst p (join→Sphere m m j)
          agree (inl u) = σS u
          agree (inr v) = sym (σS v)
          agree (push u v i) j = compPathR→PathP {p = σS u} {q = sym (σS v)}
            {r = (σS v ∙ refl) ∙ (σS u ∙ refl)} {s = cong (fst p) (σS (u ⌣S v))}
            (cong₂ _∙_ (sym (rUnit _)) (sym (rUnit _)) ∙ sym (double u v)
              ∙ cong (λ z → σS u ∙ z ∙ σS v) (sym (middle (u ⌣S v)))) j i

      abstract
        twice : pos 2 ℤ[ G ]· value ≡ ST.∣ square ∣₂
        twice = cong (value U.·_) (U.·IdR value)
          ∙ sym (mark-path (suc (r + m)) r square p (funExt λ z → agree (sphere→Join m m z)
            ∙ cong (fst p) (Iso.sec (IsoSphereJoin m m) z)))

open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import JoinCompositionClass using (mark-path)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements

private
  module O = Supplements.Construction.Octonion Polar.agreement
    using (octonion-left-unit; octonion-product; octonion-right-unit)
  module H = HopfHalfWhitehead.On.With 5 24 98 refl refl
    O.octonion-product O.octonion-left-unit O.octonion-right-unit
    using (D; D₁; D₂; D₃; cross; half; pointed; twice)
  module D = DoubleHopfFactors.On.With 5 O.octonion-product O.octonion-left-unit O.octonion-right-unit
    using (module Given; inner)
  module Q = D.Given H.D H.D₁ H.D₂ H.D₃ using (compare; outer)
  module A = WhiteheadLoopRead.At 12 using (module For; square)
  module F = A.For H.half H.pointed H.twice using (representative; twice)

G = π'Gr 28 (S₊∙ 15)

representative : S₊∙ 29 →∙ S₊∙ 15
representative = F.representative

half : fst G
half = ST.∣ representative ∣₂

square : fst G
square = ST.∣ A.square ∣₂

abstract
  twice : pos 2 ℤ[ G ]· half ≡ square
  twice = F.twice

outer : S₊∙ 22 →∙ S₊∙ 15
outer = Q.outer

inner : S₊∙ 29 →∙ S₊∙ 22
inner = D.inner

abstract
  factors : ST.∣ outer ∘∙ inner ∣₂ ≡ half
  factors = mark-path 27 12 (outer ∘∙ inner) representative
    (funExt (Q.compare H.half H.pointed (snd H.cross)))
