{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RealizeClass where

private
  module AlterRunAddition where
    -- Pointwise loop multiplication on adjoints agrees with the
    -- ordinary addition of maps out of the suspension sphere.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (toSuspPointed)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso; hom-botᵣ⁻)
    open import StemSeven.AlterRunPaths using (τ)

    Map = S₊∙ 15 →∙ S₊∙ 8
    private
      j = botᵣIso {A = S₊∙ 8} 15
      d = Iso.inv j
      u = toSuspPointed (S₊∙ 8)
      E = suspMap {A = S₊∙ 8} 14

      abstract
        single : (f : Map) (x : S₊ 15) → fst (d (E f)) x ≡ τ (fst f x)
        single f x = cong (λ w → fst w x) (Iso.ret j (u ∘∙ f))

        both : (f g : Map) (x : S₊ 15) →
          fst (d (∙Π (E f) (E g))) x ≡ τ (fst f x) ∙ τ (fst g x)
        both f g x = cong (λ w → fst w x)
          (hom-botᵣ⁻ {A = S₊∙ 8} 15 (E f) (E g)) ∙ cong₂ _∙_ (single f x) (single g x)

    abstract
      addition : (f g h : Map) →
        τ ∘ fst h ≡ (λ x → τ (fst f x) ∙ τ (fst g x)) →
        ST.∣ E h ∣₂ ≡ ·π' 15 ST.∣ E f ∣₂ ST.∣ E g ∣₂
      addition f g h p = cong ST.∣_∣₂ (sym (Iso.sec j (E h))
        ∙ cong (Iso.fun j) (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt λ x → single h x ∙ funExt⁻ p x ∙ sym (both f g x)))
        ∙ Iso.sec j (∙Π (E f) (E g)))

private
  module ActRun where
    -- A reduced perturbation factors through S¹⁴. Paired with the
    -- original product, it lifts to S⁷ ⋁ S¹⁴ for dimensional reasons.
    -- On the two axes the desired formula uses only the unit homotopies.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Sn.Multiplication using (⋀S)
    open import Cubical.HITs.Susp using (toSuspPointed; north)
    open import Cubical.HITs.Wedge.Base using (_⋁_; ⋁↪)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
    import SyntheticGeometry.Cellular.HomotopyDimension as D
    open import StemSeven.JamesDimension using (section-connectivity)
    open import StemSeven.FamilyRunCore using (X; e; Raw; Unital)

    private
      Y = S₊ 14
      W = S₊∙ 7 ⋁ S₊∙ 14
      inc : W → X × Y
      inc = ⋁↪ {A = S₊∙ 7} {B = S₊∙ 14}
      σ = fst (toSuspPointed (S₊∙ 7))
      base = snd (toSuspPointed (S₊∙ 7))
      smash : X → X → Y
      smash x y = ⋀S 7 7 (P.inr (x , y))
      abstract
        lift-pair : (f : X → X → X × Y) → T.∥ ((x y : X) → fiber inc (f x y)) ∥₁
        lift-pair f = D.sphere 7 (λ x → (y : X) → fiber inc (f x y))
          (λ x → section-connectivity 7 (D.sphere 7) 8 (λ y → fiber inc (f x y))
            (λ y → isConnectedSubtr 15 6
              (isConnected⋁↪ {A = S₊∙ 7} {B = S₊∙ 14} {n = 6} {m = 13}
                (sphereConnected 7) (sphereConnected 14) (f x y))))

        join : {a b : Path (S₊ 8) north north} → (p q : a ≡ b) → T.∥ p ≡ q ∥₁
        join {a} {b} p q = D.inhabited (isConnectedPath 1
          (isConnectedPath 2 (isConnectedPath 3
            (isConnectedSubtr 4 5 (sphereConnected 8)) north north) a b) p q)

      module For (m : Raw) (u : Unital m) (α : S₊∙ 14 →∙ S₊∙ 7) where
        E : X × Y → Type₀
        E (x , y) = σ (m x (fst α y)) ≡ σ x ∙ σ (fst α y)
        abstract
          left : (x : X) → E (x , ptSn 14)
          left x = cong σ (cong (m x) (snd α) ∙ snd u x)
            ∙ rUnit (σ x) ∙ cong (σ x ∙_) (sym (cong σ (snd α) ∙ base))
          right : (y : Y) → E (e , y)
          right y = cong σ (fst u (fst α y)) ∙ lUnit (σ (fst α y))
            ∙ cong (_∙ σ (fst α y)) (sym base)

        axes : (left e ≡ right (ptSn 14)) → (w : W) → E (inc w)
        axes h (P.inl x) = left x
        axes h (P.inr y) = right y
        axes h (P.push _ i) = h i

        abstract
          apply : T.∥ ((x y : X) → E (m x y , smash x y)) ∥₁
          apply = T.map2 (λ h s x y → subst E (snd (s x y)) (axes h (fst (s x y))))
            (join (left e) (right (ptSn 14))) (lift-pair (λ x y → m x y , smash x y))

    abstract
      split : (m : Raw) → Unital m → (α : S₊∙ 14 →∙ S₊∙ 7) →
        T.∥ ((x y : X) → σ (m (m x y) (fst α (⋀S 7 7 (P.inr (x , y))))) ≡
          σ (m x y) ∙ σ (fst α (⋀S 7 7 (P.inr (x , y))))) ∥₁
      split = For.apply

private
  module AlterRun where
    -- Change a multiplication on S⁷ by an arbitrary map S¹⁴ → S⁷
    -- along the smash quotient. The two unit laws survive, and the
    -- suspended Hopf construction changes by the double suspension.
    open import Cubical.Foundations.Prelude hiding (J)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Data.Sigma.Base using (_×_)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Sn.Multiplication using (⋀S; IdL⌣S; IdR⌣S)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (·π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import StemSeven.FamilyRunCore
    open import StemSeven.JoinOrientation public using (orient)
    open import StemSeven.JoinOrientation using (reads)
    open import StemSeven.EtaPre using (module With)
    open AlterRunAddition using (addition)
    import StemSeven.AlterRunPaths as Paths

    module For (m : Raw) (u : Unital m) (α : S₊∙ 14 →∙ S₊∙ 7) where
      correction : Raw
      correction x y = fst α (⋀S 7 7 (P.inr (x , y)))

      changed : Raw
      changed x y = m (m x y) (correction x y)

      private
        g = suspMap 13 α
        b = fst (fst orient)
        abstract
          left : (x : X) → changed e x ≡ x
          left x = cong₂ m (fst u x) (cong (fst α) (IdR⌣S {n = 7} {m = 7} x) ∙ snd α)
            ∙ snd u x

          right : (x : X) → changed x e ≡ x
          right x = cong₂ m (snd u x) (cong (fst α) (IdL⌣S {n = 7} {m = 7} x) ∙ snd α)
            ∙ snd u x

          read : direct correction ∘ b ≡ fst g
          read = reads α ∙ cong fst (With.to-normal α)

          addition-law : T.∥ Paths.τ ∘ fst (hopf orient changed) ≡
            (λ x → Paths.τ (fst (hopf orient m) x) ∙ Paths.τ (fst g x)) ∥₁
          addition-law = T.rec T.squash₁ (λ h → T.map (λ q →
            cong (_∘ b) q ∙ funExt (λ x → cong (Paths.τ (direct m (b x)) ∙_)
              (cong Paths.τ (funExt⁻ read x)))) (Paths.split m correction changed h))
            (ActRun.split m u α)

      abstract
        units : Unital changed
        units = left , right

        value : ST.∣ suspMap 14 (hopf orient changed) ∣₂ ≡ ·π' 15
          ST.∣ suspMap 14 (hopf orient m) ∣₂ ST.∣ suspMap 14 (suspMap 13 α) ∣₂
        value = T.rec (ST.squash₂ _ _) (addition (hopf orient m) g (hopf orient changed)) addition-law

    alter : (m : Raw) → Unital m → (α : S₊∙ 14 →∙ S₊∙ 7) →
      Σ[ m' ∈ Raw ] Unital m' × (ST.∣ suspMap 14 (hopf orient m') ∣₂ ≡
        ·π' 15 ST.∣ suspMap 14 (hopf orient m) ∣₂ ST.∣ suspMap 14 (suspMap 13 α) ∣₂)
    alter m u α = For.changed m u α , For.units m u α , For.value m u α

-- Under the given spherical projection, every class of odd Hopf
-- parity is realized by the Hopf construction on a unital product.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq; propBiimpl→Equiv)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.Morphisms using (module IsGroupHom)
open import StemSeven.Client using
  (G; D₇; K; Projection; SphereFibre; χ; double; bridge; stabilize; comparison-path)
open import StemSeven.FamilyRunCore
open import StemSeven.FamilyRunUnit using (multiply)
open AlterRun using (orient; alter)
import StemSeven.Parity as P

module B = GroupStr (snd G)
private module M = GroupStr (snd P.M)

image : Projection → fst G
image f = ST.∣ suspMap 14 f ∣₂

OddParity : fst K → Type₀
OddParity v = fst χ (invEq (fst bridge) v) ≡ fone

Realized : fst K → Type₀
Realized v = T.∥ Σ[ m ∈ Raw ] Unital m × (stabilize (hopf orient m) ≡ v) ∥₁

Spherical : fst K → Type₀
Spherical v = T.∥ Σ[ f ∈ Projection ] SphereFibre f × (stabilize f ≡ v) ∥₁

abstract
  odd : (f : Projection) → SphereFibre f → OddParity (stabilize f)
  odd f s = cong (fst χ) (cong (invEq (fst bridge)) (sym (comparison-path f))
    ∙ retEq (fst bridge) (image f)) ∙ P.On.hit f s

  necessary : (v : fst K) → Spherical v → OddParity v
  necessary v = T.rec (M.is-set _ _) λ { (f , s , p) → subst OddParity p (odd f s) }

  change : (m : Raw) → Unital m → (d : fst D₇) → (v : fst G) →
    image (hopf orient m) B.· fst double d ≡ v → Realized (fst (fst bridge) v)
  change m u = ST.elim (λ _ → isProp→isSet
    (λ a b i v p → T.squash₁ (a v p) (b v p) i)) λ α v q →
    let n , w , a = alter m u α
    in T.∣ n , w , sym (comparison-path (hopf orient n)) ∙ cong (fst (fst bridge)) (a ∙ q) ∣₁

  hit : (m : Raw) → Unital m → SphereFibre (hopf orient m) →
    (v : fst K) → OddParity v → Realized v
  hit m u s v p = T.rec T.squash₁ (λ { (d , r) →
    subst Realized (secEq (fst bridge) v)
      (change m u d y (cong (x B.·_) r ∙ B.·Assoc x (B.inv x) y
        ∙ cong (B._· y) (B.·InvR x) ∙ B.·IdL y)) })
      (ker∈im (P.On.exact f s diff) even)
    where
    f : Projection
    f = hopf orient m
    x y diff : fst G
    x = image f
    y = invEq (fst bridge) v
    diff = B.inv x B.· y
    even : fst χ diff ≡ M.1g
    even = IsGroupHom.pres· (snd χ) (B.inv x) y
      ∙ cong₂ M._·_ (IsGroupHom.presinv (snd χ) x) (p ∙ sym (P.On.hit f s))
      ∙ M.·InvL (fst χ x)
