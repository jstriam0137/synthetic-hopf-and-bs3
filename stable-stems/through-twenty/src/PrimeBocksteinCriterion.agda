{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimeBocksteinCriterion where

-- An oriented integral class in degree d+1 fixes an actual chart on
-- π_d[p] if the first primary group has order p and the relevant
-- skeleton is compared modulo p with a single Moore pair.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module BocksteinReading where
  -- A p-torsion integral class gives a well-defined homomorphism
  -- on spherical p-torsion one degree below. An auxiliary Bockstein
  -- lift is needed to evaluate it, but the result is independent of it.

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Function using (_∘_)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base

  private module BocksteinCoefficients where
    -- Orient the single nonzero homotopy group of the coefficient fibre
    -- by the connecting image of the fundamental integral class.
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Foundations.Isomorphism using (isoToEquiv)
    open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ-idfun∙)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; Iso-pres-gen₁)
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+10ₖ)
    open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
    open import HopfStable.Connectivity using (connected-pi'-contractible)
    open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
    open import PrimaryVanishing using (Free)
    import PrimaryVanishing
    import SphereLoopGenerator
    import CoefficientFibre
    import IntegralQuotient

    module At (n k : ℕ) where
      module A = CoefficientFibre.At n
      module B = A.For (suc k)
      open A using (L; d)
      open B using (module Q; module V; p; F)
      private
        D = S₊∙ d
        G = π'Gr (suc n) D
        H = π'Gr (suc n) L
        K = π'Gr n F
        α : D →∙ L
        α = A.up ∘ Tr.∣_∣ₕ , Kn→ΩKn+10ₖ d
        unit = S.∣ idfun∙ D ∣₂
        δ = Q.B→fib n

        abstract
          conn : isConnectedFun (4 + n) (fst α)
          conn = isConnectedComp A.up Tr.∣_∣ₕ _
            (isEquiv→isConnected _ (snd (isoToEquiv A.e)) _) (truncation-unit-connected _)

          integral : GroupEquiv G H
          integral = BijectionIsoToGroupEquiv (bijIso (π'∘∙Hom (suc n) α)
            (post-injective (suc n) α (subst (λ j → isConnectedFun j (fst α)) (+-comm 2 d) conn))
            (post-surjective (suc n) α (subst (λ j → isConnectedFun j (fst α)) (+-comm 1 d)
              (isConnectedFunSubtr (3 + n) 1 _ conn))))

          onto : isSurjective δ
          onto x = Q.Ker-fib→A⊂Im-B→fib n x
            (isContr→isProp (connected-pi'-contractible {A = L} n
              (subst (λ j → isConnected j (typ L)) (+-comm 2 (suc n)) A.connected)) _ _)

        z = fst (fst integral) unit
        degree = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv integral))
          (GroupIso→GroupHom (πₙ'Sⁿ≅ℤ (suc n)))

        module C = IntegralQuotient.At {H} {K} k z
          (Iso-pres-gen₁ G H unit (πₙ'Sⁿ-gen-by-idfun (suc n)) (GroupEquiv→GroupIso integral))
          degree (cong (fst (GroupIso→GroupHom (πₙ'Sⁿ≅ℤ (suc n)))) (retEq (fst integral) unit)
            ∙ πₙ'Sⁿ≅ℤ-idfun∙ (suc n)) δ onto
          (Q.Im-A→B⊂Ker-B→fib n _ T.∣ z , V.action (suc n) z ∣₁)
          (λ x h → T.map (λ { (v , t) → v , sym (V.action (suc n) v) ∙ t })
            (Q.Ker-B→fib⊂Im-A→B n x h))

      abstract
        chart : GroupEquiv (ℤGroup/ p) (π'Gr n F)
        chart = C.chart

        free : Free p (π'Gr n (Ω L))
        free = PrimaryVanishing.At.via p e (SphereLoopGenerator.free (suc n) (suc k))
          where
          e : GroupEquiv G (π'Gr n (Ω L))
          e = compGroupEquiv integral (GroupIso→GroupEquiv (compGroupIso (π'Gr≅πGr (suc n) L)
            (compGroupIso (invGroupIso (GrIso-πΩ-π {A = L} n)) (invGroupIso (π'Gr≅πGr n (Ω L))))))

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty
  open import Cubical.ZCohomology.Base
  open import Cubical.ZCohomology.Properties using (is2ConnectedKn; Kn→ΩKn+10ₖ)
  open import Cubical.ZCohomology.GroupStructure using (0ₖ; 0ₕ)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
  open import StemSeven.JamesPowers using (mul; mulK; represented)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import CellObstruction using (Null)
  import TorsionFibreLifts

  open S using (∣_∣₂)

  module At (n k : ℕ) (X : Pointed₀) (a : coHom (5 + n) (typ X)) where
    module C = BocksteinCoefficients.At (3 + n) k
    open C using (module A; module B)
    open B using (F; p)
    d = 5 + n
    G = π'Gr (3 + n) X
    comm = π'-comm (2 + n) {A = X}
    module Primary = Torsion G comm p
    H = π'Gr (3 + n) F

    LiftOf : coHom d (typ X) → Type₀
    LiftOf b = Σ[ g ∈ X →∙ F ] ∣ fst ∘ fst g ∣₂ ≡ S.map (A.up ∘_) b

    Choice : Type₀
    Choice = LiftOf a

    read : Choice → GroupHom Primary.group H
    fst (read (g , _)) x = fst (π'∘∙Hom (3 + n) g) (fst x)
    snd (read (g , _)) = makeIsGroupHom (λ x y →
      Cubical.Algebra.Group.Morphisms.IsGroupHom.pres· (snd (π'∘∙Hom (3 + n) g)) (fst x) (fst y))

    private
      cf : isConnected 3 (typ F)
      cf = isConnectedSubtr' (2 + n) 3 B.conn
      module Same = TorsionFibreLifts.At (3 + n) p {X = X} (A.A.pow p)
        (isConnectedSubtr' (3 + n) 3 A.connected) C.free

      abstract
        realize : (b : coHom d (typ X)) → mul p b ≡ 0ₕ d →
          T.∥ LiftOf b ∥₁
        realize = S.elim {B = λ b → mul p b ≡ 0ₕ d → T.∥ LiftOf b ∥₁} (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
          λ f t → T.rec {A = ((λ x → mulK p (f x)) ≡ λ _ → 0ₖ d)} {P = T.∥ LiftOf ∣ f ∣₂ ∥₁} T.squash₁ (λ e →
            let g : typ X → typ F
                g x = A.up (f x) , A.power p _ ∙ cong A.up (funExt⁻ e x) ∙ Kn→ΩKn+10ₖ d
            in Tr.rec {n = 1} T.squash₁ (λ r → T.∣ (g , r) , refl ∣₁)
              (fst (isConnectedPath 1 (isConnectedSubtr 2 1 cf) (g (pt X)) (pt F))))
            (Iso.fun S.PathIdTrunc₀Iso (sym (represented d p f) ∙ t))

        recover : (b : coHom d (typ X)) → S.map (A.down ∘_) (S.map (A.up ∘_) b) ≡ b
        recover = S.elim {B = λ b → S.map (A.down ∘_) (S.map (A.up ∘_) b) ≡ b} (λ _ → S.isSetPathImplicit) λ f → cong ∣_∣₂ (funExt λ x → Iso.ret A.e (f x))

    abstract
      choices : mul p a ≡ 0ₕ d → T.∥ Choice ∥₁
      choices = realize a

      same : (v w : Choice) (x : fst Primary.group) → fst (read v) x ≡ fst (read w) x
      same (g , e) (h , r) x = T.rec {A = fst ∘ fst g ≡ fst ∘ fst h} (S.squash₂ _ _) (λ t →
        Same.Compare.same cf g h t (fst x) (snd x))
        (Iso.fun S.PathIdTrunc₀Iso (e ∙ sym r))

      live : ¬ a ≡ 0ₕ d → (w : Choice) → ¬ Null (fst (fst w))
      live h (g , t) = T.rec Cubical.Data.Empty.isProp⊥ λ { (z , r) → h
        (sym (recover a) ∙ cong (S.map (A.down ∘_)) (sym t)
         ∙ cong ∣_∣₂ (funExt λ x → cong (A.down ∘ fst) (funExt⁻ r x))
         ∙ Tr.rec {n = 1} (S.squash₂ _ _) (λ b → cong ∣_∣₂ (funExt λ _ → b))
           (fst (isConnectedPath 1 (is2ConnectedKn (4 + n)) (A.down (fst z)) (0ₖ d)))) }

      restrict : ¬ a ≡ 0ₕ d → (w : Choice) → {Y : Type₀} (i : Y → typ X) →
        isConnectedFun d i → ¬ Null (fst (fst w) ∘ i)
      restrict h w i conn z = live h w (T.map (λ { (v , e) → v , funExt
        (Iso.inv (elim.isIsoPrecompose i d (λ x → (fst (fst w) x ≡ v) ,
          isOfHLevelPath' d B.trunc _ _) conn) (funExt⁻ e)) }) z)

private module PrimeCoordinate where
  -- A nonzero homomorphism between groups of prime order gives a
  -- choice-independent coordinate even when the source chart is mere.
  open import Cubical.Foundations.Equiv using (isEquiv; isPropIsEquiv; invEq)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
  open import Cubical.Data.Nat.Order using (_<_; pred-≤-pred)
  open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
  import Cubical.Data.Fin.Base
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import StemSeven.TorsionTransfer using (Inverse; inverse)
  open import StemSeven.Cyclic120 using (module Chart)

  module At (q : ℕ) (u : (k : ℕ) → k < suc q → Inverse (3 + q) (2 + k)) where
    p = 3 + q
    C = ℤGroup/ p
    module On {A B : Group₀} (f : GroupHom A B) (live : ¬ ((x : fst A) → isInKer f x))
      (target : GroupEquiv C B) where
      private
        module J = Chart (2 + q) B target
        module B = GroupStr (snd B)

        module From (e : GroupEquiv C A) where
          module I = Chart (2 + q) A e
          module A = GroupStr (snd A)
          x = I.generator
          y = fst f x

          abstract
            nonzero : ¬ y ≡ B.1g
            nonzero h = live λ z → cong (fst f) (sym (I.generates z))
              ∙ homPresℤ· f x (pos (fst (invEq (fst e) z)))
              ∙ cong (pos (fst (invEq (fst e) z)) ℤ[ B ]·_) h
              ∙ rUnitℤ· B (pos (fst (invEq (fst e) z)))

            scalar : (n : ℕ) → n < p → ¬ (n ≡ zero) → Inverse p n
            scalar zero _ h = Empty.rec (h refl)
            scalar 1 _ _ = inverse p 1 1 0 refl
            scalar (suc (suc n)) h _ = u n (pred-≤-pred (pred-≤-pred h))

            inject : isInjective f
            inject z h = test _ (<ᵗ→< {n = fst (invEq (fst e) z)} {m = p} (snd (invEq (fst e) z)))
              (I.generates z)
              where
              test : (i : ℕ) → i < p → pos i ℤ[ A ]· x ≡ z → z ≡ A.1g
              test zero _ t = sym t
              test (suc i) j t = Empty.rec (nonzero (sym (snd a B y (J.period y))
                ∙ cong (pos (fst a) ℤ[ B ]·_) (sym (homPresℤ· f x (pos (suc i))) ∙ cong (fst f) t ∙ h)
                ∙ rUnitℤ· B (pos (fst a))))
                where
                a : Inverse p (suc i)
                a = scalar (suc i) j Cubical.Data.Nat.snotz

            root : Σ[ v ∈ fst A ] fst f v ≡ J.generator
            root = pos (fst a) ℤ[ A ]· x , homPresℤ· f x (pos (fst a))
              ∙ cong (pos (fst a) ℤ[ B ]·_) (sym (J.generates y)) ∙ snd a B _ (J.period J.generator)
              where
              i : Cubical.Data.Fin.Base.Fin p
              i = invEq (fst target) y
              a : Inverse p (fst i)
              a = scalar (fst i) (<ᵗ→< {n = fst i} {m = p} (snd i))
                (λ z → nonzero (sym (J.generates y) ∙ cong (λ j → pos j ℤ[ B ]· J.generator) z))

            onto : isSurjective f
            onto z = T.∣ pos m ℤ[ A ]· fst root , homPresℤ· f (fst root) (pos m)
              ∙ cong (pos m ℤ[ B ]·_) (snd root) ∙ J.generates z ∣₁
              where
              m : ℕ
              m = fst (invEq (fst target) z)

          equiv : isEquiv (fst f)
          equiv = snd (fst (BijectionIsoToGroupEquiv (bijIso f inject onto)))

      equivalence : T.∥ GroupEquiv C A ∥₁ → GroupEquiv A B
      equivalence s = (fst f , T.rec (isPropIsEquiv _) From.equiv s) , snd f

open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₕ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Foundations.Equiv using (secEq)
open import StemSeven.JamesPowers using (mul)
open import StemSeven.TorsionTransfer using (Inverse)
open import LoopDetection using (Killed)
open import ThreeByThree using (send)
open import PrimeCofibreTransfer using (Comparison)
import GroupEquivalenceDescent

import PrimaryHurewicz

module At (n q : ℕ) (u : (k : ℕ) → k < suc q → Inverse (3 + q) (2 + k))
  (X : Pointed₀) (a : coHom (5 + n) (typ X))
  (killed : mul (3 + q) a ≡ 0ₕ (5 + n)) (nonzero : ¬ a ≡ 0ₕ (5 + n)) where
  p = 3 + q
  d = 4 + n
  module A = BocksteinReading.At n (suc q) X a
  open A using (module Primary; Choice; read; H)
  Pair : Pointed₀ → Type₁
  Pair Z = Σ[ v ∈ (S₊∙ d →∙ S₊∙ d) ]
    isConnected 5 (P.cofib (fst v)) × Killed p (π'Gr (3 + n) (P.cofib∙ (fst v))) ×
    (Σ[ f ∈ (typ Z → P.cofib (fst v)) ] Comparison p f)
  Cover : Type₁
  Cover = Σ[ Z ∈ Pointed₀ ] Σ[ i ∈ (Z →∙ X) ]
    isConnectedFun (5 + n) (fst i) × isConnected 4 (typ Z) × Pair Z

  module Given (source : T.∥ GroupEquiv (ℤGroup/ p) Primary.group ∥₁)
    (cover : T.∥ Cover ∥₁) where
    private
      module P₀ = PrimaryHurewicz.At n p A.C.B.F A.C.B.conn A.C.B.trunc A.C.B.period
      module On (w : Choice) (silent : (x : fst Primary.group) → isInKer (read w) x) where
        g = fst w
        abstract
          square : {Z : Pointed₀} (i : Z →∙ X) (x : fst (π'Gr (3 + n) Z)) →
            fst (π'∘∙Hom (3 + n) (g ∘∙ i)) x ≡
            fst (π'∘∙Hom (3 + n) g) (fst (π'∘∙Hom (3 + n) i) x)
          square i = S.elim (λ _ → S.isSetPathImplicit) λ h → cong S.∣_∣₂ (∘∙-assoc g i h)

          impossible : Cover → Empty.⊥
          impossible (Z , i , c , cz , v , cy , yp , f , test) =
            A.restrict nonzero w (fst i) c (D.detect (λ x h → square i x ∙ silent
              (fst (π'∘∙Hom (3 + n) i) x , send {n = p} (π'∘∙Hom (3 + n) i) x h)))
            where module D = P₀.Pair.Source v cy yp {X = Z} cz f test (g ∘∙ i)

      abstract
        live : (w : Choice) → ¬ ((x : fst Primary.group) → isInKer (read w) x)
        live w h = T.rec Empty.isProp⊥ (On.impossible w h) cover

      result : Choice → GroupEquiv Primary.group H
      result w = PrimeCoordinate.At.On.equivalence q u (read w) (live w) A.C.chart source

      module D = GroupEquivalenceDescent.Independent result A.same

    abstract
      evaluate : GroupEquiv Primary.group H
      evaluate = D.descend (A.choices killed)

      formula : (w : Choice) (x : fst Primary.group) → fst (fst evaluate) x ≡ fst (read w) x
      formula w x = cong (λ z → fst (fst z) x) (D.computes (A.choices killed) w)

      chart : GroupEquiv (ℤGroup/ p) Primary.group
      chart = compGroupEquiv A.C.chart (invGroupEquiv evaluate)

      normalized : (w : Choice) → fst (read w) (fst (fst chart) fone) ≡ fst (fst A.C.chart) fone
      normalized w = sym (formula w _) ∙ secEq (fst evaluate) _
