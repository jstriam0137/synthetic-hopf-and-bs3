{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeIntegralCorrection where

-- The closed lift to the product is unique. Its integral section
-- uses fixed words and projective powers, so the resulting map on U
-- depends on the cohomology class alone.

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeIntegralChoice where
  -- Only the projective factor contributes to Bockstein homology in
  -- degree 63 on the product. The other summands have explicit primitives.

  private module ProbeFibrePrimitive where
    -- The two omitted Bockstein words are exactly the defining
    -- equations of the previous fibre. Only one coefficient remains.
    open import Cubical.Foundations.Prelude hiding (J; lift)
    open IsGroupHom

    open import Cubical.Data.Bool using (true≢false)
    import Cubical.Data.Empty
    open import Cubical.Data.Sigma using (Σ≡Prop)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
    open import TowerProbeFibres using (V′; j; module β; module I)
    open import SteenrodCoefficient using (module Window; module B)
    import ProbeSingleBit
    import ProbeFirstContraction as Primitive
    import ProbeDecoder

    module Over (g : Window.Basis.Generate 50 12) (ext : Window.Basis.Extend 50 12)
        (base : Window.Basis.Generate 61 1) where
      module F = Primitive.WindowMap 50 11 ext using (module A; module B; m; reads)

      module Q = ProbeSingleBit.Over base ext
      module V = AbGroupStr (snd (H V′ 63))
      module D = ProbeDecoder.At (H V′ 63) (At.red-two V′ 63) using (line)
      f : K 51 →∙ K 62
      f = Sq⁺∙ 54 8 ∘∙ (Sq⁺∙ 51 3 ∘∙ idfun∙ (K 51))
      axis : fst (H V′ 63)
      axis = coHomFun∙ 63 j (SqRed⁺ 62 1 ∣ f ∣₂)
      read = D.line axis
      G = compGroupHom Q.l read
      J = compGroupHom (compGroupHom F.m (SqRed⁺Hom 62 1)) (coHomHom∙ 63 j)

      private
        abstract
          nonzero : axis ≡ V.0g → Cubical.Data.Empty.⊥
          nonzero e = true≢false (sym (Q.L₁.compute 3 (1 ∷ 8 ∷ 3 ∷ []) tt)
            ∙ sym (Q.L₁.project (1 ∷ 8 ∷ 3 ∷ []) refl)
            ∙ cong (fst Q.l) (transportRefl (SqRed⁺ 62 1 ∣ f ∣₂))
            ∙ Q.kernel (SqRed⁺ 62 1 ∣ f ∣₂) e)

          mono : isInjective read
          mono true p = Cubical.Data.Empty.rec (nonzero p)
          mono false p = refl

          p8x3x1 : fst J (F.B.point (8 ∷ 3 ∷ 1 ∷ [])) ≡ fst G (F.B.point (8 ∷ 3 ∷ 1 ∷ []))
          p8x3x1 = cong (coHomFun∙ 63 j) (cong (SqRed⁺ 62 1)
              (F.reads (8 ∷ 3 ∷ 1 ∷ []) ((7 , refl) , (2 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
              ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 62 1)))
            ∙ pres1 (snd (coHomHom∙ 63 j))
            ∙ sym (cong (fst read) (snd Q.ℓ₁ (8 ∷ 3 ∷ 1 ∷ []) ((7 , refl) , (2 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl))

          p8x4 : fst J (F.B.point (8 ∷ 4 ∷ [])) ≡ fst G (F.B.point (8 ∷ 4 ∷ []))
          p8x4 = cong (coHomFun∙ 63 j) (cong (SqRed⁺ 62 1)
              (F.reads (8 ∷ 4 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , tt , tt) refl)
              ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 62 1)))
            ∙ pres1 (snd (coHomHom∙ 63 j))
            ∙ sym (cong (fst read) (snd Q.ℓ₁ (8 ∷ 4 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , tt , tt) refl))

          p9x2x1 : fst J (F.B.point (9 ∷ 2 ∷ 1 ∷ [])) ≡ fst G (F.B.point (9 ∷ 2 ∷ 1 ∷ []))
          p9x2x1 = cong (coHomFun∙ 63 j) (cong (SqRed⁺ 62 1)
              (F.reads (9 ∷ 2 ∷ 1 ∷ []) ((8 , refl) , (5 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl
              ∙ sym (F.A.on-point (8 ∷ 2 ∷ 1 ∷ []) refl) ∙ transportRefl (SqRed⁺ 54 8 (SqRed⁺ 52 2 (SqRed⁺ 51 1 F.B.u))))
              ∙ sym Q.right)
            ∙ Q.dies Q.b
            ∙ sym (cong (fst read) (snd Q.ℓ₁ (9 ∷ 2 ∷ 1 ∷ []) ((8 , refl) , (5 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl))

          p9x3 : fst J (F.B.point (9 ∷ 3 ∷ [])) ≡ fst G (F.B.point (9 ∷ 3 ∷ []))
          p9x3 = cong (coHomFun∙ 63 j) (cong (SqRed⁺ 62 1)
              (F.reads (9 ∷ 3 ∷ []) ((8 , refl) , (3 , refl) , (2 , refl) , tt , tt) refl
              ∙ sym (F.A.on-point (8 ∷ 3 ∷ []) refl) ∙ transportRefl ∣ f ∣₂)
              )

            ∙ sym (cong (fst read) (snd Q.ℓ₁ (9 ∷ 3 ∷ []) ((8 , refl) , (3 , refl) , (2 , refl) , tt , tt) refl))

          p10x2 : fst J (F.B.point (10 ∷ 2 ∷ [])) ≡ fst G (F.B.point (10 ∷ 2 ∷ []))
          p10x2 = cong (coHomFun∙ 63 j) (cong (SqRed⁺ 62 1)
              (F.reads (10 ∷ 2 ∷ []) ((9 , refl) , (6 , refl) , (1 , refl) , tt , tt) refl)
              ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 62 1)))
            ∙ pres1 (snd (coHomHom∙ 63 j))
            ∙ sym (cong (fst read) (snd Q.ℓ₁ (10 ∷ 2 ∷ []) ((9 , refl) , (6 , refl) , (1 , refl) , tt , tt) refl))

          p11x1 : fst J (F.B.point (11 ∷ 1 ∷ [])) ≡ fst G (F.B.point (11 ∷ 1 ∷ []))
          p11x1 = cong (coHomFun∙ 63 j) (cong (SqRed⁺ 62 1)
              (F.reads (11 ∷ 1 ∷ []) ((10 , refl) , (9 , refl) , (0 , refl) , tt , tt) refl
              ∙ sym (F.A.on-point (10 ∷ 1 ∷ []) refl) ∙ transportRefl (SqRed⁺ 52 10 (SqRed⁺ 51 1 F.B.u)))
              ∙ sym Q.left)
            ∙ Q.dies (fst Q.pr Q.a)
            ∙ sym (cong (fst read) (snd Q.ℓ₁ (11 ∷ 1 ∷ []) ((10 , refl) , (9 , refl) , (0 , refl) , tt , tt) refl))

          p12 : fst J (F.B.point (12 ∷ [])) ≡ fst G (F.B.point (12 ∷ []))
          p12 = cong (coHomFun∙ 63 j) (cong (SqRed⁺ 62 1)
              (F.reads (12 ∷ []) ((11 , refl) , tt , tt) refl)
              ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 62 1)))
            ∙ pres1 (snd (coHomHom∙ 63 j))
            ∙ sym (cong (fst read) (snd Q.ℓ₁ (12 ∷ []) ((11 , refl) , tt , tt) refl))

          same : (x : fst (H (K 51) 63)) → fst J x ≡ fst G x
          same = F.B.all g (λ x → fst J x ≡ fst G x) (λ _ → V.is-set _ _)
            (pres1 (snd J) ∙ sym (pres1 (snd G)))
            (λ x y a b → pres· (snd J) x y ∙ cong₂ V._+_ a b ∙ sym (pres· (snd G) x y))
            (p8x3x1 , p8x4 , p9x2x1 , p9x3 , p10x2 , p11x1 , p12 , tt)

      abstract
        lift : (x : fst (H V′ 63)) →
          T.∥ Σ[ a ∈ fst (H (K 51) 63) ] fst J a ≡ x ∥₁ →
          Σ[ g ∈ (V′ →∙ K 62) ] SqRed⁺ 62 1 ∣ g ∣₂ ≡ x
        lift x h = out (T.rec unique (λ { (a , p) → fst Q.l a , sym (same a) ∙ p }) h)
          where
          E : Type
          E = Σ[ b ∈ Bool ] fst read b ≡ x
          unique : isProp E
          unique (b , p) (c , q) = Σ≡Prop (λ _ → V.is-set _ _) (isInjective→isMono read mono {x = b} {y = c} (p ∙ sym q))
          out : E → Σ[ g ∈ (V′ →∙ K 62) ] SqRed⁺ 62 1 ∣ g ∣₂ ≡ x
          out (false , p) = const∙ _ _ , pres1 (snd (SqRed⁺Hom {A = V′} 62 1)) ∙ p
          out (true , p) = f ∘∙ j , sym (SqRed⁺-natural 62 1 j ∣ f ∣₂) ∙ p

  open import Cubical.Foundations.Prelude
  open IsGroupHom

  open import TowerProbeEquations using (module I; module C; module From)
  open import TowerProbe using (G; P)
  open import TowerProbeFibres using (V′; U₀; j; p; module β) renaming (module I to T₆₃)

  import ProbeIntegralWords
  import ProbeProjectiveSection
  import IntegralModTwoSum
  open import TwentyRelativeDomain using (add)
  open import TowerProbeFibreReadings using (injective64)
  import ProbeFibreBockstein
  import SingleEMBasis

  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr; isConnectedZero; isConnectedSusp)
  open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
  open import TowerProbe using (module L)
  import ProbeFirstContraction as Primitive
  import StablePrimitiveClass
  import TowerProbeRange

  R = Product∙ V′ (K 48)
  left : U₀ →∙ P
  left = fst , refl
  l : P →∙ U₀
  l = (λ y → y , pt R) , refl
  private
    module A = Primitive.On48 (SingleEMBasis.Window.generate 47 15 (32 , refl))
      (SingleEMBasis.Window.extend 47 15 (32 , refl))
      (SingleEMBasis.Window.extend 47 16 (31 , refl)) using (module F; fill)
    module B = Primitive.On51 (SingleEMBasis.Window.generate 50 12 (38 , refl))
      (SingleEMBasis.Window.extend 50 12 (38 , refl))
      (SingleEMBasis.Window.extend 50 13 (37 , refl)) using (module F; fill)
    module N (d : ℕ) = AbGroupStr (snd (H R d))
    module M = AbGroupStr (snd (H U₀ 63))
    module F = StablePrimitiveClass.Split ℤ/2 63 50 47 {A = V′} {B = K 48}
      TowerProbeRange.S.connected (isConnectedEM 48) (34 , refl)
    abstract
      rising : (n : ℕ) → isConnected n (typ (L.U n))
      rising zero = isConnectedZero _
      rising (suc n) = isConnectedSusp n (rising n)

      connected : isConnected 42 (typ R)
      connected = connected-sigma {A = typ V′} {B = λ _ → typ (K 48)} 42
        (isConnectedSubtr 42 10 TowerProbeRange.S.connected)
        (λ _ → isConnectedSubtr 42 7 (isConnectedEM 48))

    module Z = StablePrimitiveClass.Split ℤ/2 63 41 40 {A = P} {B = R}
      (rising 43) connected (18 , refl) using (combine; q; r)

    bound : {X Y : Pointed₀} (f : X →∙ Y) (z : fst (H Y 63)) → SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 →
      SqRed⁺ 63 1 (coHomFun∙ 63 f z) ≡ 0ₕ∙ 64
    bound f z q = sym (SqRed⁺-natural 63 1 f z) ∙ cong (coHomFun∙ 64 f) q ∙ pres1 (snd (coHomHom∙ 64 f))

    abstract
      bound₁ : (y : fst (H V′ 63)) → SqRed⁺ 63 1 y ≡ 0ₕ∙ 64 →
        T.∥ Σ[ x ∈ fst (H (K 51) 63) ] coHomFun∙ 63 j (SqRed⁺ 62 1 (fst B.F.m x)) ≡ y ∥₁
      bound₁ y q = T.map (λ { (a , t) → a ,
        cong (coHomFun∙ 63 j)
          (B.fill a (injective64 (SqRed⁺ 63 1 a) (SqRed⁺-natural 63 1 j a ∙ cong (SqRed⁺ 63 1) t ∙ q))) ∙ t })
        (ProbeFibreBockstein.antecedent (SingleEMBasis.Window.generate 61 2 (59 , refl))
          (SingleEMBasis.Window.extend 61 3 (58 , refl)) y (0ₕ∙ 64)
          (q ∙ sym (pres1 (snd (coHomHom∙ 64 j)))))

    module Words = ProbeIntegralWords.Over (SingleEMBasis.Window.generate 47 15 (32 , refl))
      (SingleEMBasis.Window.extend 47 15 (32 , refl)) using (representative)
    module Bit = ProbeFibrePrimitive.Over (SingleEMBasis.Window.generate 50 12 (38 , refl))
      (SingleEMBasis.Window.extend 50 12 (38 , refl))
      (SingleEMBasis.Window.generate 61 1 (60 , refl)) using (lift; module Q)
    module Sum = IntegralModTwoSum.At 62 using (reads; sum)

    abstract
      at-v : (z : fst (H V′ 63)) → SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 →
        Σ[ g ∈ (V′ →∙ K 62) ] SqRed⁺ 62 1 ∣ g ∣₂ ≡ z
      at-v z q = Bit.lift z (bound₁ z q)

      at-k : (z : fst (H (K 48) 63)) → SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 →
        Σ[ g ∈ (K 48 →∙ K 62) ] SqRed⁺ 62 1 ∣ g ∣₂ ≡ z
      at-k z q = fst (Words.representative z) , cong (SqRed⁺ 62 1) (snd (Words.representative z)) ∙ A.fill z q

      at-r : (z : fst (H R 63)) → SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 →
        Σ[ g ∈ (R →∙ K 62) ] SqRed⁺ 62 1 ∣ g ∣₂ ≡ z
      at-r z q = add 62 (fst a ∘∙ F.p) (fst b ∘∙ F.q) ,
          cong (SqRed⁺ 62 1) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62) refl))
        ∙ pres· (snd (SqRed⁺Hom {A = R} 62 1)) (coHomFun∙ 62 F.p ∣ fst a ∣₂) (coHomFun∙ 62 F.q ∣ fst b ∣₂)
        ∙ cong₂ (N._+_ 63)
          (sym (SqRed⁺-natural 62 1 F.p ∣ fst a ∣₂) ∙ cong (coHomFun∙ 63 F.p) (snd a))
          (sym (SqRed⁺-natural 62 1 F.q ∣ fst b ∣₂) ∙ cong (coHomFun∙ 63 F.q) (snd b))
        ∙ sym (F.combine z (coHomFun∙ 63 F.l z) (coHomFun∙ 63 F.r z) refl refl)
        where
        a : Σ[ g ∈ (V′ →∙ K 62) ] SqRed⁺ 62 1 ∣ g ∣₂ ≡ coHomFun∙ 63 F.l z
        a = at-v (coHomFun∙ 63 F.l z) (bound F.l z q)
        b : Σ[ g ∈ (K 48 →∙ K 62) ] SqRed⁺ 62 1 ∣ g ∣₂ ≡ coHomFun∙ 63 F.r z
        b = at-k (coHomFun∙ 63 F.r z) (bound F.r z q)

      reduce : {X : Pointed₀} (f : X →∙ K 62) → ∣ T₆₃.s ∘∙ (β.β ∘∙ f) ∣₂ ≡ SqRed⁺ 62 1 ∣ f ∣₂
      reduce f = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)
        ∙ cong (coHomFun∙ 63 f) Bit.Q.reduction
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)

  abstract
    choose : (z : fst (H U₀ 63)) → SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 →
      Σ[ g ∈ (U₀ →∙ T₆₃.Z) ] ∣ T₆₃.s ∘∙ g ∣₂ ≡ z
    choose z q = Sum.sum (fst a ∘∙ left) (β.β ∘∙ (fst b ∘∙ Z.q)) ,
      Sum.reads (fst a ∘∙ left) (β.β ∘∙ (fst b ∘∙ Z.q))
      ∙ cong₂ M._+_
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)
          ∙ cong (coHomFun∙ 63 left) (snd a))
        (reduce (fst b ∘∙ Z.q) ∙ sym (SqRed⁺-natural 62 1 Z.q ∣ fst b ∣₂) ∙ cong (coHomFun∙ 63 Z.q) (snd b))
      ∙ sym (Z.combine z (coHomFun∙ 63 l z) (coHomFun∙ 63 Z.r z) refl refl)
      where
      a : Σ[ g ∈ (P →∙ T₆₃.Z) ] ∣ T₆₃.s ∘∙ g ∣₂ ≡ coHomFun∙ 63 l z
      a = ProbeProjectiveSection.section (coHomFun∙ 63 l z)
      b : Σ[ g ∈ (R →∙ K 62) ] SqRed⁺ 62 1 ∣ g ∣₂ ≡ coHomFun∙ 63 Z.r z
      b = at-r (coHomFun∙ 63 Z.r z) (bound Z.r z q)

open import Cubical.Foundations.Prelude
open IsGroupHom

open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import TowerProbeEquations using (module I; module C; module From)
open import TowerProbeFibres using (U₀) renaming (module I to T₆₃)
open import TowerProbe using (G)
import ProbeClosedLift

module Over (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open From c
  private
    module F = ProbeClosedLift.Over c e using (kernel; closed)
    module V = AbGroupStr (snd (H U₀ 63))
    module W = AbGroupStr (snd (H U₀ 64))
    module A = AbGroupStr (snd (H U 63))

    Choice : fst (H U 63) → Type
    Choice x = Σ[ z ∈ fst (H U₀ 63) ] (coHomFun∙ 63 p₀ z ≡ x) × (SqRed⁺ 63 1 z ≡ 0ₕ∙ 64)

    abstract
      unique : (x : fst (H U 63)) → isProp (Choice x)
      unique x (z , p , q) (y , r , s) = Σ≡Prop (λ _ → isProp× (A.is-set _ _) (W.is-set _ _))
        (sym (V.+IdR z) ∙ cong (z V.+_) (sym (At.red-two U₀ 63 y)) ∙ V.+Assoc z y y
          ∙ cong (V._+ y) (F.kernel (z V.+ y)
            (pres· (snd (coHomHom∙ 63 p₀)) z y ∙ cong₂ A._+_ p r ∙ At.red-two U 63 x)
            (pres· (snd (SqRed⁺Hom {A = U₀} 63 1)) z y ∙ cong₂ W._+_ q s ∙ W.+IdL _))
          ∙ V.+IdL _)

  abstract
    represent : (x : fst (H U 63)) → SqRed⁺ 63 1 x ≡ 0ₕ∙ 64 →
      Σ[ g ∈ (U →∙ T₆₃.Z) ] ∣ T₆₃.s ∘∙ g ∣₂ ≡ x
    represent x q = choose (T.rec (unique x) (λ z → z) (F.closed x q))
      where
      choose : Choice x → Σ[ g ∈ (U →∙ T₆₃.Z) ] ∣ T₆₃.s ∘∙ g ∣₂ ≡ x
      choose (z , p , t) = fst a ∘∙ p₀ ,
        cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)
        ∙ cong (coHomFun∙ 63 p₀) (snd a) ∙ p
        where
        a : Σ[ g ∈ (U₀ →∙ T₆₃.Z) ] ∣ T₆₃.s ∘∙ g ∣₂ ≡ z
        a = ProbeIntegralChoice.choose z t
