{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesSpan where

open import Cubical.Foundations.Prelude

private
  module JamesFourDimension where
    -- Prefixing one sphere costs two dimensions. The intermediate James
    -- pushout still fits in the dimension bound for the preceding stage.
    open import Cubical.Foundations.Equiv using (invEquiv)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊)
    import Cubical.HITs.PropositionalTruncation as PT
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    open import JamesLowDimension using (module Stage; Dimension; section-connectivity)

    private
      prefix : (d : ℕ) {A : Type₀} → Dimension d A → Dimension (suc (suc d)) (S₊ 2 × A)
      prefix d {A} dim F c = PT.map (λ f z → f (fst z) (snd z))
        (Dim.sphere 2 (λ x → (y : A) → F (x , y))
          (λ x → section-connectivity d dim 3 (λ y → F (x , y)) (λ y → c (x , y))))

      twice : ℕ → ℕ
      twice 0 = 0
      twice (suc n) = suc (suc (twice n))

      seam : (n : ℕ) → Dimension (twice n) (Stage.𝕁 n) →
        Dimension (twice (suc n)) (Stage.𝕁 (suc n)) →
        Dimension (twice (suc n)) (Stage.𝕁Push n)
      seam n a b = Dim.pushout (suc (twice n)) _ _ (Dim.weaken a) (prefix (twice n) a) b

      step : (n : ℕ) → Dimension (twice n) (Stage.𝕁 n) →
        Dimension (twice (suc n)) (Stage.𝕁 (suc n)) →
        Dimension (twice (suc (suc n))) (Stage.𝕁 (suc (suc n)))
      step n a b = Dim.along-equiv (invEquiv (Stage.𝕁ₙ₊₂≃Pushout n))
        (Dim.pushout (suc (twice (suc n))) _ _ (Dim.weaken (seam n a b))
          (prefix (twice (suc n)) b) (Dim.weaken (Dim.weaken b)))

    abstract
      dim-stage : (n : ℕ) → Dimension (twice n) (Stage.𝕁 n)
      dim-stage 0 = Dim.along-equiv (invEquiv Stage.𝕁₀≃Unit) Dim.unit
      dim-stage 1 = Dim.along-equiv (invEquiv Stage.𝕁₁≃X) (Dim.sphere 2)
      dim-stage (suc (suc n)) = step n (dim-stage n) (dim-stage (suc n))

      dim-stage₄ : Dimension 8 (Stage.𝕁 4)
      dim-stage₄ = dim-stage 4

private
  module JamesFourRead where
    -- Reading four-letter words suffices to represent every S⁹ → ΩS³,
    -- and on single letters this is the suspension unit.
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.Pointed
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (toSusp)
    import Cubical.HITs.SequentialColimit as Colim
    import Cubical.HITs.James.Inductive.Base as I
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π')
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
    open import JamesLowDimension using (module Stage)
    open import JamesRimPrimaryLift using (module J₂)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    open import StemSeven.ProjectiveExtension using (L; module Sphere)
    open import StemSeven.SphereAction using (module Read)

    J4 = Stage.𝕁 4

    private
      a = botᵣIso {A = S₊∙ 2} 9
      module R = J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))
      line2 : S₊ 2 → Stage.𝕁 2
      line2 z = I.incl (z I.∷ I.[])
      bottom : (z : S₊ 2) → fst J₂.C≃J₂ (P.inr z) ≡ line2 z
      bottom z = cong (invEq Stage.𝕁₂≃P[X×X←X⋁X→X] ∘ fst J₂.M≃J₂push) (retEq J₂.M≃C (P.inr z))
        ∙ retEq Stage.𝕁₂≃P[X×X←X⋁X→X] (line2 z)

    line4 : S₊ 2 → J4
    line4 z = I.incl (I.incl (line2 z))

    r4 : J4 → L
    r4 = fst R.∞≃Ω ∘ Stage.inl∞ 2 (sphereConnected 2) 4

    abstract
      r4-line : (z : S₊ 2) → r4 (line4 z) ≡ toSusp (S₊∙ 2) z
      r4-line z = cong (fst R.∞≃Ω)
        (sym (cong Colim.incl (bottom z) ∙ Colim.push (line2 z) ∙ Colim.push (I.incl (line2 z))))
        ∙ R.bottom-is-suspension-unit z

      connected : isConnectedFun 10 r4
      connected = isConnectedComp _ _ _
        (isEquiv→isConnected _ (snd R.∞≃Ω) _) (Stage.isConnectedInl 2 (sphereConnected 2) 4)

      represent : (f : S₊ 9 → L) →
        PT.∥ Σ[ y ∈ (S₊ 9 → J4) ] r4 ∘ y ≡ f ∥₁
      represent f = PT.map (λ h → (λ t → fst (h t)) , funExt (λ t → snd (h t)))
        (Dim.sphere 9 (λ t → fiber r4 (f t)) (λ t → connected (f t)))

      onto : (x : π' 10 (S₊∙ 3)) → PT.∥ Σ[ y ∈ (S₊ 9 → J4) ] Sphere.value 8 (r4 ∘ y) ≡ x ∥₁
      onto = ST.elim (λ _ → isProp→isSet PT.squash₁) λ g →
        PT.map (λ { (y , p) → y , cong (Sphere.value 8) p
          ∙ Read.pointed 8 (Iso.inv a g) ∙ cong ST.∣_∣₂ (Iso.sec a g) })
          (represent (fst (Iso.inv a g)))

private
  module ProjectiveFactor where
    -- Every map from the boundary sphere into CP⁴ lifts to the total
    -- circle bundle, because the classifying map has 2-truncated target.
    -- The lifted self-map of the sphere acts by its integral degree.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (retEq; invEq; _≃_)
    open import Cubical.Foundations.GroupoidLaws using (rCancel)
    open import Cubical.Foundations.HLevels using (isOfHLevelPlus; isOfHLevelPath')
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (ℤ)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereElim; sphereConnected)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as PT
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; hom-botᵣ)
    open import TorusSmallRestriction using (BT)
    open import StemSeven.ProjectiveExtension using (module CP; module Sphere; total; attach; L; obs)

    abstract
      bundle : (y : S₊ 9 → CP.HP 4) → PT.∥ Σ[ d ∈ (S₊ 9 → CP.Total 4) ] CP.projection 4 ∘ d ≡ y ∥₁
      bundle y = PT.map (λ p → (λ z → y z , section p z) , refl)
        (Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
          (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt BT) (CP.classifier 4 (y (ptSn 9))))))
        where
        P : S₊ 9 → Type₀
        P z = CP.principal 4 (y z)
        section : P (ptSn 9) → (z : S₊ 9) → P z
        section = sphereElim 8 {A = P} (λ z → isOfHLevelPlus 6 (isOfHLevelPath' 3
          (Tr.isOfHLevelTrunc 4) (pt BT) (CP.classifier 4 (y z))))

      factoring : (e : CP.Total 4 ≃ S₊ 9) (y : S₊ 9 → CP.HP 4) →
        PT.∥ Σ[ d ∈ (S₊∙ 9 →∙ S₊∙ 9) ] (λ x → CP.projection 4 (invEq e (fst d x))) ≡ y ∥₁
      factoring e y = PT.rec PT.squash₁ (λ { (u , eq) → PT.map
        (λ p → (fst e ∘ u , p) ,
          (funExt (λ x → cong (CP.projection 4) (retEq e (u x))) ∙ eq))
        (Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
          (isConnectedSubtr 2 8 (sphereConnected 9)) (fst e (u (ptSn 9))) (ptSn 9)))) }) (bundle y)

      factor : (y : S₊ 9 → CP.HP 4) →
        PT.∥ Σ[ d ∈ (S₊∙ 9 →∙ S₊∙ 9) ] attach 4 ∘ fst d ≡ y ∥₁
      factor = factoring (total 4)

private
  module ProjectiveScalar where
    -- Every map from the boundary sphere into CP⁴ lifts to the total
    -- circle bundle, because the classifying map has 2-truncated target.
    -- The lifted self-map of the sphere acts by its integral degree.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (retEq)
    open import Cubical.Foundations.GroupoidLaws using (rCancel)
    open import Cubical.Foundations.HLevels using (isOfHLevelPlus; isOfHLevelPath')
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (ℤ)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereElim; sphereConnected)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as PT
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; hom-botᵣ)
    open import TorusSmallRestriction using (BT)
    open import StemSeven.ProjectiveExtension using (module CP; module Sphere; total; attach; L; obs)

    open ProjectiveFactor public using (bundle; factor)
    import StemSeven.SphereAction as Action

    private
      G = π'Gr 9 (S₊∙ 3)
      H = π'Gr 8 (S₊∙ 9)
      module A = Action.Read 8
      unit : fst H
      unit = ST.∣ idfun∙ _ ∣₂

    abstract
      apply : (w : S₊ 9 → L) (d : S₊∙ 9 →∙ S₊∙ 9) →
        (Σ[ k ∈ ℤ ] ST.∣ d ∣₂ ≡ k ℤ[ H ]· unit) →
        Σ[ k ∈ ℤ ] Sphere.value 8 (w ∘ fst d) ≡ k ℤ[ G ]· Sphere.value 8 w
      apply w d (k , p) = k , (U.natural d ∙ cong (fst U.read) p
        ∙ homPresℤ· U.read unit k ∙ cong (k ℤ[ G ]·_) (sym (U.natural (idfun∙ _))))
        where
        module U = A.Along (S₊∙ 9) w

      scale : (w : S₊ 9 → L) (d : S₊∙ 9 →∙ S₊∙ 9) →
        Σ[ k ∈ ℤ ] Sphere.value 8 (w ∘ fst d) ≡ k ℤ[ G ]· Sphere.value 8 w
      scale w d = apply w d (πₙ'Sⁿ-gen-by-idfun 8 ST.∣ d ∣₂)

      through : (w : S₊ 9 → L) (a : S₊ 9 → L) (d : S₊∙ 9 →∙ S₊∙ 9)
        → w ∘ fst d ≡ a →
        Σ[ k ∈ ℤ ] Sphere.value 8 a ≡ k ℤ[ G ]· Sphere.value 8 w
      through w a d eq = fst (scale w d) , (cong (Sphere.value 8) (sym eq) ∙ snd (scale w d))

      multiple : (f : CP.HP 4 → L) (y : S₊ 9 → CP.HP 4) →
        PT.∥ Σ[ k ∈ ℤ ] Sphere.value 8 (f ∘ y) ≡ k ℤ[ π'Gr 9 (S₊∙ 3) ]· obs 4 f ∥₁
      multiple f y = PT.map (λ { (d , eq) → through (f ∘ attach 4) (f ∘ y) d (cong (λ v → f ∘ v) eq) })
        (factor y)

-- The comparison CP⁴ ← J₄(S²) sends one letter to the projective line.
-- Thus the two readings agree there. After restricting to S⁹ and
-- multiplying by eight they agree on every representative.
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.PropositionalTruncation as T
open import JamesLowDimension using (module Stage)
open import StemSeven.FromThree using (S)
open import StemSeven.JamesThirdStem using (EtaOnto)
open JamesFourDimension using (dim-stage₄)
open JamesFourRead using (J4; r4; r4-line; line4; onto)
open import StemSeven.JamesRestriction using (Factor; module On; scale)
open import StemSeven.ProjectiveExtension using (L; module CP; module Sphere; power; obs; basis; line)
open import StemSeven.ProjectiveFour using (Result; bottom)
open ProjectiveScalar using (multiple)
open import StemSeven.SpanFive using (Span)
import StemSeven.ProjectiveApproximation as A

private
  i₁ = I.incl {X∙ = S₊∙ 2} {n = 1}
  i₂ = I.incl {X∙ = S₊∙ 2} {n = 2}
  i₃ = I.incl {X∙ = S₊∙ 2} {n = 3}
  j = i₃ ∘ i₂ ∘ i₁

  abstract
    approx : T.∥ A.Result line4 ∥₁
    approx = A.lift dim-stage₄ line4 r4 r4-line

    first : (f g : J4 → L) → ((x : S₊ 2) → f (line4 x) ≡ g (line4 x)) →
      (z : Stage.𝕁 1) → f (j z) ≡ g (j z)
    first f g p z = subst (λ a → f (j a) ≡ g (j a))
      (retEq Stage.𝕁₁≃X z) (p (fst Stage.𝕁₁≃X z))

    agreement : (d : L → L) (f : CP.HP 4 → L) →
      ((z : CP.HP 1) → f (bottom z) ≡ d (basis z)) → (a : A.Result line4) →
      (z : Stage.𝕁 1) → d (r4 (j z)) ≡ f (fst a (j z))
    agreement d f p (g , e) = first (d ∘ r4) (f ∘ g) λ z →
      cong d (r4-line z ∙ cong (toSusp (S₊∙ 2)) (sym (secEq line z)))
      ∙ sym (p (invEq line z)) ∙ cong f (sym (e z))

  module Using (eta : EtaOnto) (b : Factor i₁ 4) (c : Factor i₂ 6) (d : Factor i₃ 8) where
    module U = On i₁ i₂ i₃ b c d eta

    abstract
      compare : (m n : ℕ) (f : CP.HP 4 → L) →
        ((z : CP.HP 1) → f (bottom z) ≡ power m (power n (basis z))) →
        (a : A.Result line4) (x : fst S) (y : S₊ 9 → J4) →
        Sphere.value 8 (r4 ∘ y) ≡ x →
        T.∥ Σ[ k ∈ ℤ ] (pos 8 ℤ[ S ]· (pos m ℤ[ S ]· (pos n ℤ[ S ]· x))) ≡
          (pos 8 ℤ[ S ]· (k ℤ[ S ]· obs 4 f)) ∥₁
      compare m n f p a x y eq = T.map (λ { (k , r) → k ,
        (cong (pos 8 ℤ[ S ]·_) (sym (scale 8 m (power n ∘ r4 ∘ y)
          ∙ cong (pos m ℤ[ S ]·_) (scale 8 n (r4 ∘ y) ∙ cong (pos n ℤ[ S ]·_) eq)))
        ∙ U.agree (power m ∘ power n ∘ r4) (f ∘ fst a)
          (agreement (power m ∘ power n) f p a) y
        ∙ cong (pos 8 ℤ[ S ]·_) r) }) (multiple f (fst a ∘ y))

abstract
  span : EtaOnto → Factor i₁ 4 → Factor i₂ 6 → Factor i₃ 8 →
    (v : Result) → Span S (obs 4 (fst v))
  span eta b c d (f , p) x = T.rec2 T.squash₁
    (λ a → λ { (y , eq) → Using.compare eta b c d 56 24 f p a x y eq })
    approx (onto x)

  scaled : EtaOnto → Factor i₁ 4 → Factor i₂ 6 → Factor i₃ 8 →
    (m n : ℕ) (f : CP.HP 4 → L) →
    ((z : CP.HP 1) → f (bottom z) ≡ power m (power n (basis z))) →
    (x : fst S) → T.∥ Σ[ k ∈ ℤ ]
      (pos 8 ℤ[ S ]· (pos m ℤ[ S ]· (pos n ℤ[ S ]· x))) ≡
      (pos 8 ℤ[ S ]· (k ℤ[ S ]· obs 4 f)) ∥₁
  scaled eta b c d m n f p x = T.rec2 T.squash₁
    (λ a → λ { (y , eq) → Using.compare eta b c d m n f p a x y eq })
    approx (onto x)
