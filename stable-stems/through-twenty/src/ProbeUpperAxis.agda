{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeUpperAxis where

-- The two paths in degree 63, the path in degree 61, and the
-- penultimate path in degree 64. A closed first coordinate is
-- represented integrally. Only the marked fourth observation
-- and the restriction to the eighth axis survive in degree 63.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeUpperCoefficient where
  open IsGroupHom

  open import SteenrodCoefficient using (module Window; module B)
  import SphereReductionDomain

  import Cubical.Data.Empty
  open import Cubical.Data.Sum.Base using (inl; inr)
  import BinaryLineKernel
  open import BinarySubspace using (has; prop; base; add)
  module I = SphereReductionDomain.At 61
  private
    module A = Window 59 3 using (module Basis; Test; on-point; u; zero-on)
    module D = Window 61 1 using (module Basis; Test; on-point; u; zero-on)
    module E = Window 62 0 using (module Basis; all; on-point; u)

  module Given (ga : A.Basis.Generate) (gd : D.Basis.Generate) (ge : E.Basis.Generate) where
    abstract
      sixth : (χ : A.Test)
        → fst χ (SqRed⁺ 60 3 A.u) ≡ false
        → fst χ (SqRed⁺ 61 2 (SqRed⁺ 60 1 A.u)) ≡ false
        → (x : fst (H (K 60) 63)) → fst χ x ≡ false
      sixth χ a b = A.zero-on ga χ
        (cong (fst χ) (sym (A.on-point (2 ∷ 1 ∷ []) refl) ∙ transportRefl (SqRed⁺ 61 2 (SqRed⁺ 60 1 A.u))) ∙ b ,
         cong (fst χ) (sym (A.on-point (3 ∷ []) refl) ∙ transportRefl (SqRed⁺ 60 3 A.u)) ∙ a , tt)
      seventh : (χ : D.Test)
        → fst χ (SqRed⁺ 62 1 D.u) ≡ false
        → (x : fst (H (K 62) 63)) → fst χ x ≡ false
      seventh χ a = D.zero-on gd χ
        (cong (fst χ) (sym (D.on-point (1 ∷ []) refl) ∙ transportRefl (SqRed⁺ 62 1 D.u)) ∙ a , tt)
      eighth : {Y : Pointed₀} (i : Y →∙ K 63) (nz : (∣ i ∣₂ ≡ 0ₕ∙ 63) → Cubical.Data.Empty.⊥)
        (x : fst (H (K 63) 63)) → coHomFun∙ 63 i x ≡ 0ₕ∙ 63 → x ≡ 0ₕ∙ 63
      eighth {Y} i nz x p = T.rec (AbGroupStr.is-set (snd (H (K 63) 63)) _ _) (λ where
        (inl z) → z
        (inr z) → Cubical.Data.Empty.rec (nz
          (sym (cong ∣_∣₂ (∘∙-idʳ i)) ∙ cong (coHomFun∙ 63 i) (sym z) ∙ p))) (cases x)
        where
        module L = BinaryLineKernel.At (H (K 63) 63) (At.red-two (K 63) 63) E.u
        cases : (y : fst (H (K 63) 63)) → has L.line y
        cases = E.all ge (has L.line) (prop L.line) (base L.line) (add L.line)
          (T.∣ inr (sym (E.on-point [] refl) ∙ transportRefl E.u) ∣₁ , tt)

import Cubical.HITs.SetTruncation as ST
open IsGroupHom

open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import Cubical.Relation.Nullary using (¬_)
open import SteenrodCoefficient using (module Window; module B)
import StablePrimitiveClass

module I = ProbeUpperCoefficient.I

A = Product∙ (K 62) (K 63)
D = Product∙ (K 60) A
Z = Product∙ I.Z D
p₅ : Z →∙ I.Z
p₅ = fst , refl
p₆ : Z →∙ K 60
p₆ = (λ z → fst (snd z)) , refl
p₇ : Z →∙ K 62
p₇ = (λ z → fst (snd (snd z))) , refl
p₈ : Z →∙ K 63
p₈ = (λ z → snd (snd (snd z))) , refl
i₈ : K 63 →∙ Z
i₈ = (λ y → pt I.Z , pt (K 60) , pt (K 62) , y) , refl
private
  High : Pointed₀ → Type
  High X = isConnected 60 (typ X)
  abstract
    combine : (A B : Pointed₀) → High A → High B → High (Product∙ A B)
    combine A B c d = connected-sigma {A = typ A} {B = λ _ → typ B} 60 c (λ _ → d)
    c₅ : High I.Z
    c₅ = isConnectedSubtr 60 3 (isConnectedKn 61)
    c₆ : High (K 60)
    c₆ = isConnectedSubtr 60 1 (isConnectedEM 60)
    c₇ : High (K 62)
    c₇ = isConnectedSubtr 60 3 (isConnectedEM 62)
    c₈ : High (K 63)
    c₈ = isConnectedSubtr 60 4 (isConnectedEM 63)
    cA : High A
    cA = combine (K 62) (K 63) c₇ c₈
    cD : High D
    cD = combine (K 60) A c₆ cA

connected : isConnected 60 (typ Z)
connected = combine I.Z D c₅ cD

private
  module N = Functor ℤ/2 63 using (compose; homotopy)
  module W = Window 59 3 using (module Basis; u)
  module T₁ = Window 61 1 using (module Basis; u)
  module O = Window 62 0 using (module Basis)

module At-map {X : Pointed₀} (χ : AbGroupHom (H X 63) Scalars) where
  private
    module Pair {Y D : Pointed₀} (cY : High Y) (cD : High D)
        (r : X →∙ Product∙ Y D) (u : fst (H (Product∙ Y D) 63)) where
      module P = StablePrimitiveClass.Split ℤ/2 63 58 58 {A = Y} {B = D} cY cD (53 , refl)
      open P public using (l; p; q) renaming (r to right)
      a = coHomFun∙ 63 l u
      b = coHomFun∙ 63 right u
      pull = compGroupHom (coHomHom∙ 63 r) χ
      abstract
        vanishes : fst χ (coHomFun∙ 63 (p ∘∙ r) a) ≡ false →
          fst χ (coHomFun∙ 63 (q ∘∙ r) b) ≡ false → fst χ (coHomFun∙ 63 r u) ≡ false
        vanishes h k = cong (fst pull) (P.combine u a b refl refl) ∙ pres· (snd pull) _ _
          ∙ cong₂ (AbGroupStr._+_ (snd Scalars)) (cong (fst χ) (N.compose r p a) ∙ h)
            (cong (fst χ) (N.compose r q b) ∙ k)

  module Given (ga : W.Basis.Generate) (gd : T₁.Basis.Generate) (ge : O.Basis.Generate)
      (bock : (x : fst (H X 62)) → fst χ (SqRed⁺ 62 1 x) ≡ false)
      (third : (x : fst (H X 60)) → fst χ (SqRed⁺ 60 3 x) ≡ false)
      (z : X →∙ Z)
      (bit : fst χ (SqRed⁺ 61 2 (SqRed⁺ 60 1 ∣ p₆ ∘∙ z ∣₂)) ≡ false) where
    private
      module C = ProbeUpperCoefficient.Given ga gd ge using (eighth; seventh; sixth)
      module Pull (Y : Pointed₀) (j : X →∙ Y) where
        u = compGroupHom (coHomHom∙ 63 j) χ
      abstract
        five : (j : X →∙ I.Z) (x : fst (H I.Z 63)) → fst χ (coHomFun∙ 63 j x) ≡ false
        five j = ST.elim (λ _ → isProp→isSet (B.is-set _ _)) λ f →
          cong (fst (Pull.u _ j)) (I.gap f) ∙ pres1 (snd (Pull.u _ j))
        six : (j : X →∙ K 60) → fst χ (SqRed⁺ 61 2 (SqRed⁺ 60 1 ∣ j ∣₂)) ≡ false →
          (x : fst (H (K 60) 63)) → fst χ (coHomFun∙ 63 j x) ≡ false
        six j h = C.sixth (Pull.u _ j)
          (cong (fst χ) (SqRed⁺-natural 60 3 j W.u) ∙ third _)
          (cong (fst χ) (SqRed⁺-natural 61 2 j (SqRed⁺ 60 1 W.u)
            ∙ cong (SqRed⁺ 61 2) (SqRed⁺-natural 60 1 j W.u
               ∙ cong (SqRed⁺ 60 1) (cong ∣_∣₂ (∘∙-idʳ j)))) ∙ h)
        seven : (j : X →∙ K 62) (x : fst (H (K 62) 63)) → fst χ (coHomFun∙ 63 j x) ≡ false
        seven j = C.seventh (Pull.u _ j)
          (cong (fst χ) (SqRed⁺-natural 62 1 j T₁.u) ∙ bock _)

    abstract
      vanishes : {Y : Pointed₀} (i : Y →∙ K 63) (nz : ¬ (∣ i ∣₂ ≡ 0ₕ∙ 63))
        (x : fst (H Z 63)) → coHomFun∙ 63 i (coHomFun∙ 63 i₈ x) ≡ 0ₕ∙ 63 →
        fst χ (coHomFun∙ 63 z x) ≡ false
      vanishes i nz x p = L.vanishes (five _ _) (M.vanishes
        (six _ (cong (λ f → fst χ (SqRed⁺ 61 2 (SqRed⁺ 60 1 ∣ f ∣₂)))
         (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl) ∙ bit) _)
        (R.vanishes (seven _ _) final))
        where
        module L = Pair c₅ cD z x
        module M = Pair c₆ cA (L.q ∘∙ z) L.b
        module R = Pair c₇ c₈ (M.q ∘∙ (L.q ∘∙ z)) M.b
        j : X →∙ K 63
        j = R.q ∘∙ (M.q ∘∙ (L.q ∘∙ z))
        final : fst χ (coHomFun∙ 63 j R.b) ≡ false
        final = cong (fst (Pull.u _ j)) (C.eighth i nz R.b
          (cong (coHomFun∙ 63 i)
            (N.compose R.right M.right L.b
            ∙ N.compose (M.right ∘∙ R.right) L.right x
            ∙ N.homotopy _ i₈ (λ _ → refl) x) ∙ p))
          ∙ pres1 (snd (Pull.u _ j))
