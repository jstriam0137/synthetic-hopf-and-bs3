{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EleventhCubic where

private
  module EleventhExtension where
    -- Degree-18 classes on the fibre of ΩS⁷ → ΩS¹³ extend to ΩS⁷.
    -- The only obstruction is a map S¹¹ → (F → Z), detected on S⁶.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.HLevels hiding (extend)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.Transport using (subst⁻; substSubst⁻)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Susp using (north; south; merid; toSusp; toSuspPointed)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Connected
    open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere; inhabited)
    open import StemSeven.JamesDimension using (section-connectivity)

    module On {U Z : Type₀} (h : U → typ (Ω (S₊∙ 13)))
      (j : S₊ 6 → fiber h refl) (cj : isConnectedFun 17 j)
      (cZ : isConnected 19 Z) (hZ : isOfHLevel 20 Z) where
      private
        F = fiber h refl
        V = typ (Ω (S₊∙ 13))
        M : V → Type₀
        M v = fiber h v → Z
        x₀ = ptSn 11

        module At (t : S₊ 11 → F → Z) where
          E : F → Type₀
          E z = fiber (λ (a : S₊ 11 → Z) (_ : Unit) → a x₀) (λ _ → t x₀ z)
          a b : (z : F) → E z
          a z = (λ x → t x z) , refl
          b z = (λ _ → t x₀ z) , refl

          level : (z : F) → isOfHLevel 9 (E z)
          level z = isOfHLevelPrecomposeConnected 9 11 (λ _ → Z , hZ) (λ _ → x₀)
            (isConnectedPoint 11 (sphereConnected 11) x₀) _

          restricted : T.∥ ((z : S₊ 6) → a (j z) ≡ b (j z)) ∥₁
          restricted = T.rec T.squash₁ (λ p → T.map
            (λ q z i → (λ x → p i x z) , λ r _ → q z i r)
            (sphere 6 (λ z → PathP (λ i → p i x₀ z ≡ t x₀ (j z)) refl refl)
              (λ z → isConnectedSubtr 7 10
                (isConnectedPathP 17 {A = λ i → p i x₀ z ≡ t x₀ (j z)}
                  (isConnectedPath 18 cZ _ _) _ _))))
            (inhabited (isConnectedPath 1 (section-connectivity 11 (sphere 11) 2 _
              (λ x → section-connectivity 6 (sphere 6) 13 _ (λ _ → cZ)))
              (λ x z → t x (j z)) (λ x z → t x₀ (j z))))

          abstract
            flat : T.∥ ((x : S₊ 11) → t x ≡ t x₀) ∥₁
            flat = T.map (λ q x → funExt λ z → cong (λ u → fst u x)
              (Iso.inv (elim.isIsoPrecompose j 8
              (λ z → (a z ≡ b z) , isOfHLevelPath' 8 (level z) _ _)
              (isConnectedFunSubtr 8 9 j cj)) q z)) restricted

        σ = toSusp (S₊∙ 12)
        at-base = snd (toSuspPointed (S₊∙ 12))
        N = M ∘ σ

        quiet : (v : V) → v ≡ refl → (t : S₊ 11 → M v) → T.∥ ((x : S₊ 11) → t x ≡ t x₀) ∥₁
        quiet v p = subst (λ w → (t : S₊ 11 → M w) → T.∥ ((x : S₊ 11) → t x ≡ t x₀) ∥₁)
          (sym p) At.flat
        module Sphere (v : N north) where
          edge : S₊ 11 → N south
          edge x = subst N (merid x) v
          l = merid x₀
          compare = subst⁻ N l ∘ edge
          Fill = (x : S₊ 11) → PathP (λ i → N (merid x i)) v (edge x₀)
          along : T.∥ Fill ∥₁
          along = T.map (λ p x → toPathP
            (sym (substSubst⁻ N l (edge x)) ∙ cong (subst N l) (p x) ∙ substSubst⁻ N l (edge x₀)))
            (quiet _ at-base compare)

          out : Fill → (x : S₊ 12) → N x
          out f north = v
          out f south = edge x₀
          out f (merid x i) = f x i

      abstract
        extend : (v : F → Z) → T.∥ Σ[ s ∈ (U → Z) ] ((u : F) → s (fst u) ≡ v u) ∥₁
        extend v = T.map make (Sphere.along v′)
          where
          v′ : N north
          v′ = subst⁻ M at-base v
          e : Iso ((z : V) → M z) ((x : S₊ 12) → N x)
          e = elim.isIsoPrecompose σ 20
            (λ z → M z , isOfHLevelΠ 20 (λ _ → hZ))
            (isConnectedFunSubtr 20 4 σ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12)))
          make : Sphere.Fill v′ → Σ[ s ∈ (U → Z) ] ((u : F) → s (fst u) ≡ v u)
          make f = (λ x → r (h x) (x , refl)) , λ u →
              (λ i → r (snd u i) (fst u , λ k → snd u (i ∧ k)))
              ∙ cong (λ g → g u) (sym (fromPathP (cong r at-base))
                ∙ cong (subst M at-base) (cong (λ s → s north) (Iso.sec e (Sphere.out v′ f)))
                ∙ substSubst⁻ M at-base v)
            where
            r : (z : V) → M z
            r = Iso.inv e (Sphere.out v′ f)

-- The integral cubic class on ΩS⁷ generates degree eighteen with
-- arbitrary coefficients. Its triple restricts to zero on the
-- James fibre. On relative spheres we can cancel three over ℤ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; secEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (·Comm; ·suc→0)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; coHomGr; rUnitₖ)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import CellObstruction using (Null)
open import SevenRestriction using (U; V; encode; u)
open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
open import DividedCoordinates using (cup)
import JamesWordClasses
open JamesWordClasses.At 4 using (linear; quadratic; cubic)
import SixLetterProduct as Product
import SixLetterTest as Test
import WordClasses
import CoefficientShift as Shift
import EleventhTransgression

private
  K = coHomK 18
  triple : K → K
  triple x = x +ₖ (x +ₖ x)
  t : U → K
  t = cubic ∘ fst encode

  module Basis (A : AbGroup ℓ-zero) where
    six : Coordinates 6 linear (EM∙ A 6)
    six = WordClasses.First.linear A 5 Test.connected linear (λ _ _ → refl)

    second : Coordinates 12 quadratic (EM∙ A 12)
    second = WordClasses.Step.raise A 5 4 linear quadratic (Shift.On.shift 6 4 A (cup 6 6))
      (Shift.On.shifts 6 4 A (cup 6 6)) (λ f w x → With.At.add A 11 f _ _) six

    abstract
      basis : Coordinates 18 t (EM∙ A 18)
      basis = transport-coordinates encode 18 cubic (EM∙ A 18)
        (WordClasses.Step.raise A 5 10 quadratic cubic (Shift.On.shift 6 10 A (cup 6 12))
          (Shift.On.shifts 6 10 A (cup 6 12)) (λ f w x → With.At.add A 17 f _ _) second)

  H = coHomGr 18 (S₊ 18)
  e = Hⁿ-Sⁿ≅ℤ 17
  d = GroupIso→GroupHom e
  abstract
    cancel : (x : fst H) → pos 3 ℤ[ H ]· x ≡ S.∣ (λ _ → 0ₖ 18) ∣₂ →
      x ≡ S.∣ (λ _ → 0ₖ 18) ∣₂
    cancel x p = sym (Iso.ret (fst e) x) ∙ cong (Iso.inv (fst e))
      (·suc→0 (fst d x) 2 (·Comm _ _ ∙ ℤ·≡· (pos 3) _
        ∙ sym (homPresℤ· d x (pos 3)) ∙ cong (fst d) p ∙ IsGroupHom.pres1 (snd d))
        ∙ sym (IsGroupHom.pres1 (snd d))) ∙ Iso.ret (fst e) _

    sphere : (w : S₊ 18 → K) → Null (triple ∘ w) → Null w
    sphere w p = T.map (0ₖ 18 ,_) (Iso.fun S.PathIdTrunc₀Iso
      (cancel S.∣ w ∣₂ (cong S.∣_∣₂ (funExt λ x → cong (w x +ₖ_) (cong (w x +ₖ_) (rUnitₖ 18 (w x))))
        ∙ T.rec (S.squash₂ _ _) (λ { (v , q) → cong S.∣_∣₂ q
          ∙ T.rec (S.squash₂ _ _) (λ r → cong S.∣_∣₂ (funExt λ _ → r))
            (inhabited (isConnectedSubtr 1 17 (isConnectedPath 18 (isConnectedKn 17) v (0ₖ 18)))) }) p)))

module On (h : U → V) (p : S.∣ u ∘ h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (j : S₊ 6 → fiber h refl) (cj : isConnectedFun 17 j) (c : fiber h refl) where
  private
    F = fiber h refl
    module R = EleventhTransgression.On j c

    abstract
      product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (h w)) ∣₂ ≡ S.∣ triple ∘ t ∣₂
      product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
        ∙ cong (S.map (_∘ fst encode)) Product.mixed

      vanish : (u refl ≡ 0ₖ 12) → (x : F) → linear (fst encode (fst x)) ⌣ₖ u (h (fst x)) ≡ 0ₖ 18
      vanish b x = cong (linear (fst encode (fst x)) ⌣ₖ_) (cong u (snd x) ∙ b)
        ∙ ⌣ₖ-0ₖ 6 12 (linear (fst encode (fst x)))

      zero : S.∣ triple ∘ t ∘ fst ∣₂ ≡ S.∣ (λ (_ : F) → 0ₖ 18) ∣₂
      zero = cong (S.map (λ (w : U → K) → (λ (x : F) → w (fst x)))) (sym product)
        ∙ T.rec (S.squash₂ _ _) (λ b → cong S.∣_∣₂ (funExt (vanish b)))
          (inhabited (isConnectedSubtr 1 11 (isConnectedPath 12 (isConnectedKn 11) (u refl) (0ₖ 12))))

      quiet : R.Quiet (t ∘ fst)
      quiet = R.Post.reflect triple (t ∘ fst) sphere
        (T.rec (R.prop _) (λ q → subst R.Quiet (sym q) (R.constant (isConnectedKn 17) (0ₖ 18)))
          (Iso.fun S.PathIdTrunc₀Iso zero))

  abstract
    factor : (A : AbGroup ℓ-zero) (g : U → EM A 18) →
      T.∥ Σ[ k ∈ (K → EM A 18) ] (k ∘ t ≡ g) ∥₁
    factor A g = T.map (fst (invEq b S.∣ g ∣₂) ,_)
      (Iso.fun S.PathIdTrunc₀Iso (secEq b S.∣ g ∣₂))
      where
      b : (coHomK-ptd 18 →∙ EM∙ A 18) ≃ S.∥ (U → EM A 18) ∥₂
      b = realize 18 t (EM∙ A 18) , Basis.basis A

    pull : (A : AbGroup ℓ-zero) (g : U → EM A 18) → R.Quiet (g ∘ fst)
    pull A g = T.rec (R.prop _) (λ { (k , q) → subst R.Quiet
      (cong (λ (w : U → EM A 18) (x : F) → w (fst x)) q)
      (R.Post.preserve k (t ∘ fst) (isConnectedKn 17) (isConnectedEM {G' = A} 18) quiet) })
      (factor A g)

    every : (A : AbGroup ℓ-zero) (f : F → EM A 18) → R.Quiet f
    every A f = T.rec (R.prop f) (λ { (g , w) → subst R.Quiet (funExt w) (pull A g) })
      (EleventhExtension.On.extend {Z = EM A 18} h j cj (isConnectedEM {G' = A} 18) (hLevelEM A 18) f)
