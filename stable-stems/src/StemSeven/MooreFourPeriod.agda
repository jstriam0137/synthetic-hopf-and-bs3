{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreFourPeriod where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import StemSeven.CircleExponents using (Exponent)

private
  module MooreDoubling where
    -- From P⁸(2) to P⁸(4) the map which doubles the bottom cell and
    -- preserves the top kills the whole kernel of collapse in π₉.
    -- Its composite with collapse is onto π₉(S⁸).
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isConnectedSuspMap)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.MooreLow using (send; eight-seven)
    open import StemSeven.DoubleSeven using (A; d; eight; nine)
    open import StemSeven.PairCollapse using (inc; collapse; module Under)
    import StemSeven.SphereCoextension as Co
    import StemSeven.PeriodCarry as Carry

    U = P.cofib∙ (fst d)
    p : U →∙ S₊∙ 8
    p = collapse , refl
    G = π'Gr 8 U
    H = π'Gr 8 (S₊∙ 8)
    project = π'∘∙Hom 8 p

    private
      step = suspMapπ'Hom {A = A} 7
      module Low = Carry.On (inc (fst d)) (isConnectedSubtr 6 2 (sphereConnected 7))
        (inrConnected 7 (λ _ → tt) (fst d)
          (isConnected→isConnectedFun 7 (isConnectedSubtr 7 1 (sphereConnected 7))))

      abstract
        onto : isSurjective step
        onto = ST.elim (λ _ → isProp→isSet T.squash₁) λ v →
          T.map (λ { (w , e) → ST.∣ w ∣₂ , cong ST.∣_∣₂ e })
            (isConnectedSuc→isSurjection {n = 5} (isConnectedSuspMap 7 6) v)

        project-onto : isSurjective project
        project-onto x = T.rec T.squash₁ (λ { (b , e) →
          T.map (λ { (w , q) → ST.∣ w ∣₂ , q ∙ e })
            (Co.Over.extend {m = 7} d b (eight b)) }) (onto x)

        flat : (z : S₊ 9 → S₊ 7) → T.∥ ((x : S₊ 9) → fst d (z x) ≡ ptSn 7) ∥₁
        flat z = Tr.rec T.squash₁ (λ e → T.map (λ q x → cong (λ w → fst w x) q)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = d ∘∙ (z , e)} {b = const∙ _ _})
            (nine ST.∣ z , e ∣₂)))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) (z (ptSn 9)) (ptSn 7)))

        contract : (u : typ U) → collapse u ≡ ptSn 8 →
          Path (P.cofib (inc (fst d))) (P.inr u) (P.inr (P.inl tt))
        contract u q = let e = Under.sphere (fst d) in
          sym (retEq e _) ∙ cong (invEq e) (Under.law (fst d) u ∙ q ∙ sym (Under.law (fst d) (P.inl tt)))
            ∙ retEq e _

    module Along (g : A →∙ A) where
      f = g ∘∙ (d ∘∙ d)
      V = P.cofib∙ (fst f)
      K = π'Gr 8 V
      q : V →∙ S₊∙ 8
      q = collapse , refl
      quot = π'∘∙Hom 8 q

      private
        map : U →∙ V
        fst map (P.inl tt) = P.inl tt
        fst map (P.inr z) = P.inr (fst g (fst d z))
        fst map (P.push z i) = P.push z i
        snd map = refl
        up = π'∘∙Hom 8 map

        commute : q ∘∙ map ≡ p
        commute = ΣPathP (funExt e , sym (rUnit refl))
          where
          e : (x : typ U) → collapse (fst map x) ≡ collapse x
          e (P.inl tt) = refl
          e (P.inr z) = refl
          e (P.push z i) = refl

        abstract
          vanish : (y : S₊∙ 9 →∙ U) → (z : S₊ 9 → S₊ 7) →
            ((x : S₊ 9) → P.inr (z x) ≡ fst y x) → isInKer up ST.∣ y ∣₂
          vanish y z h = T.rec (ST.squash₂ _ _) (λ e →
            let v = map ∘∙ y
                eq : (x : S₊ 9) → fst v x ≡ P.inr (fst g (ptSn 7))
                eq x = cong (fst map) (sym (h x)) ∙ cong (inc (fst f) ∘ fst g) (e x)
            in cong ST.∣_∣₂ (constantPointed≡ v (funExt λ x → eq x ∙ sym (eq (ptSn 9)) ∙ snd v)))
            (flat z)

          kernel : (x : fst G) → isInKer project x → isInKer up x
          kernel = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ y e →
            T.rec (ST.squash₂ _ _) (λ h → T.rec (ST.squash₂ _ _) (λ { (z , l) → vanish y z l })
              (Low.factor (fst y) (P.inr (P.inl tt)) (λ x → contract (fst y x) (cong (λ w → fst w x) h))))
              (Iso.fun (ST.PathIdTrunc₀Iso {a = p ∘∙ y} {b = const∙ _ _}) e)

          square : (x : fst G) → pos 2 ℤ[ K ]· fst up x ≡ 1π' 9
          square x = sym (homPresℤ· up x (pos 2))
            ∙ kernel _ (homPresℤ· project x (pos 2) ∙ send 2 step eight-seven _ (onto _))

          compare : (x : fst G) → fst quot (fst up x) ≡ fst project x
          compare = ST.elim (λ _ → ST.isSetPathImplicit) λ y →
            cong ST.∣_∣₂ (sym (∘∙-assoc q map y) ∙ cong (_∘∙ y) commute)

      abstract
        cover : (x : fst H) → T.∥ Σ[ w ∈ fst K ] Σ[ e ∈ fst quot w ≡ x ]
          pos 2 ℤ[ K ]· w ≡ 1π' 9 ∥₁
        cover x = T.map (λ { (a , e) → fst up a , compare a ∙ e , square a }) (project-onto x)

-- For degree four the naive extension bound of four improves
-- to two. Every projection has a lift killed by two, and the
-- kernel of projection is killed by two as well.
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemSeven.DoubleSeven using (A; Degree; split)
open import StemSeven.MooreLow using (nine-seven)
import StemSeven.LowExcision as Ex

private
  module For (g : A →∙ A) where
    open MooreDoubling.Along g
    module L = Ex.On.At 6 6 A (fst f) (sphereConnected 7) 8 2 (4 , refl) nine-seven
    module B = GroupStr (snd K)
    module C = GroupStr (snd MooreDoubling.H)
    open IsGroupHom
    scale : GroupHom K K
    scale = (pos 2 ℤ[ K ]·_) , makeIsGroupHom (ℤ·isHom (pos 2) (Group→AbGroup K (π'-comm 7)))

    abstract
      remove : (x y : fst K) → fst quot y ≡ fst quot x → isInKer scale y → isInKer scale x
      remove x y e p = sym same ∙ L.kernel diff zero
        where
        diff : fst K
        diff = x B.· B.inv y
        zero : isInKer quot diff
        zero = pres· (snd quot) x _ ∙ cong (fst quot x C.·_)
          (presinv (snd quot) y ∙ cong C.inv e) ∙ C.·InvR _
        same : fst scale diff ≡ fst scale x
        same = pres· (snd scale) x _ ∙ cong (fst scale x B.·_)
          (presinv (snd scale) y ∙ cong B.inv p ∙ GroupTheory.inv1g K) ∙ B.·IdR _

      double : Exponent 2 K
      double x = T.rec (ST.squash₂ _ _) (λ { (y , e , p) → remove x y e p })
        (cover (fst quot x))

  short : (S₊∙ 7 →∙ S₊∙ 7) → Type₀
  short f = Exponent 2 (π'Gr 8 (P.cofib∙ (fst f)))

abstract
  period : (v : S₊∙ 7 →∙ S₊∙ 7) → Degree v → Exponent 2 (π'Gr 8 (P.cofib∙ (fst v)))
  period v p x = let g , e = split v p in T.rec (ST.squash₂ _ _)
    (λ q → subst short q (For.double g) x) (Iso.fun ST.PathIdTrunc₀Iso e)
