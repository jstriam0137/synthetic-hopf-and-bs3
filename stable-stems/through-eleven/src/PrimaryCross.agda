{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryCross where

private
  module JamesEvenRestriction where
    -- For a triple loop target, only the double suspension of a class
    -- on S³ is needed to evaluate a map out of ΩS³ in degree five.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed; toSusp;
                                         toΩ→fromSusp; fromSusp→toΩ; ΩSuspAdjointIso)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom; π'Gr)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    import StemSeven.EtaPre as P
    import AdditiveAdjunction
    import JamesRestrictionFive
    open IsGroupHom

    private
      S³ = S₊∙ 3
      σ = toSuspPointed (S₊∙ 2)
      E = compGroupHom (suspMapπ'Hom {A = S³} 5) (suspMapπ'Hom {A = S₊∙ 4} 6)

      abstract
        right : {Y : Pointed₀} {m n : ℕ} (a : S₊∙ (suc n) →∙ Ω Y)
                (b : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
          fromSusp→toΩ (toΩ→fromSusp a ∘∙ suspMap m b) ≡ a ∘∙ b
        right a b = cong fromSusp→toΩ
          (cong (toΩ→fromSusp a ∘∙_) (sym (P.With.to-normal b))
            ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
              , sym (rUnit refl))) ∙ Iso.ret ΩSuspAdjointIso _

    module On (Z : Pointed₀) (k : Ω S³ →∙ Ω (Ω (Ω Z)))
              (vanish : (v : π' 4 (Ω (Ω (Ω Z)))) → v ≡ 1π' 4) where
      private
        a = toΩ→fromSusp (k ∘∙ σ)
        top = toΩ→fromSusp (toΩ→fromSusp a)
        module D = AdditiveAdjunction.On.At S³ 4
        module L = AdditiveAdjunction.On.At Z 6
        module M = AdditiveAdjunction.On.At (Ω Z) 5
        module N = AdditiveAdjunction.On.At (Ω (Ω Z)) 4
        post = π'∘∙Hom 7 top
        target = π'Gr 7 Z
        down = S.map N.down
        read = π'∘∙Hom 4 k
        module R = JamesRestrictionFive.On (Ω (Ω Z)) vanish k (Ω→ a)
          (λ x → cong (λ z → fst z x) (sym (Iso.ret ΩSuspAdjointIso (k ∘∙ σ))))

        abstract
          formula : (x : π' 6 S³) → fst read (S.map D.down x)
            ≡ down (S.map M.down (S.map L.down (fst post (fst E x))))
          formula x = R.compare (S.map D.down x) ∙ aux x
            where
            step : (f : S₊∙ 6 →∙ S³) → S.∣ Ω→ a ∘∙ D.down f ∣₂ ≡
              S.∣ N.down (M.down (L.down (top ∘∙ suspMap 6 (suspMap 5 f)))) ∣₂
            step f = cong S.∣_∣₂
              (→∙Homogeneous≡ (isHomogeneousPath _ _)
                (funExt (λ x → sym (Ω→∘ a f (toSusp (S₊∙ 5) x))))
              ∙ cong N.down (sym (cong M.down (right (toΩ→fromSusp a) (suspMap 5 f)) ∙ right a f)))

            aux : (v : π' 6 S³) → fst (π'∘∙Hom 4 (Ω→ a)) (S.map D.down v) ≡
              down (S.map M.down (S.map L.down (fst post (fst E v))))
            aux = S.elim (λ _ → S.isSetPathImplicit) step

      abstract
        annihilate : ((v : fst target) → pos 2 ℤ[ target ]· v ≡ 1π' 8) →
          (x : π' 6 S³) (y : π' 8 (S₊∙ 5)) →
          fst E x ≡ pos 2 ℤ[ π'Gr 7 (S₊∙ 5) ]· y →
          fst read (S.map D.down x) ≡ 1π' 5
        annihilate two x y p = formula x
          ∙ cong down (cong (S.map M.down) (cong (S.map L.down)
            (cong (fst post) p ∙ homPresℤ· post y (pos 2) ∙ two (fst post y))
              ∙ pres1 (snd L.adj)) ∙ pres1 (snd M.adj)) ∙ pres1 (snd N.adj)

private
  module JamesPairAction where
    -- A criterion for multiplicativity along a chosen spherical class.
    -- The target need not be commutative. Only the reduced difference
    -- as a function of its first variable must kill this class.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    import Cubical.HITs.SetTruncation as S
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom; IsoΩSphereMap; Ω→SphereMapId2)

    module On (X Y : Pointed₀) (m n : ℕ) (u : π' (suc m) (Ω X)) where
      private
        M = S₊∙ (suc m)
        N = S₊∙ n
        A = Ω X
        B = Ω Y

      Kills : Pointed₀ → Type₀
      Kills Z = (k : A →∙ Z) → fst (π'∘∙Hom m k) u ≡ 1π' (suc m)

      module For (kill : Kills ((Ω^ n) B)) (h : A →∙ B) (v : N →∙ A) where
        private
          F = N →∙ B ∙
          kills : Kills F
          kills = subst Kills (ua∙ {A = (Ω^ n) B} {B = F}
            (isoToEquiv (IsoΩSphereMap n)) (Ω→SphereMapId2 n)) kill

          δ : typ A → S₊ n → typ B
          δ x y = fst h (x ∙ fst v y) ∙ sym (fst h x ∙ fst h (fst v y))

          same : (p q : typ B) → p ≡ q → p ∙ sym q ≡ refl
          same p q r = cong (_∙ sym q) r ∙ rCancel q

          right : (x : typ A) → δ x (pt N) ≡ refl
          right x = same _ _ (cong (fst h) (cong (x ∙_) (snd v) ∙ sym (rUnit x))
            ∙ rUnit (fst h x) ∙ cong (fst h x ∙_) (sym (cong (fst h) (snd v) ∙ snd h)))

          left : (y : S₊ n) → δ refl y ≡ refl
          left y = same _ _ (cong (fst h) (sym (lUnit (fst v y)))
            ∙ lUnit (fst h (fst v y)) ∙ cong (_∙ fst h (fst v y)) (sym (snd h)))

          difference : A →∙ F
          fst difference x = δ x , right x
          snd difference = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt left)

          recover : (p q : typ B) → p ∙ sym q ≡ refl → p ≡ q
          recover p q t = rUnit p ∙ cong (p ∙_) (sym (lCancel q)) ∙ assoc p (sym q) q
            ∙ cong (_∙ q) t ∙ sym (lUnit q)

        Preserves : (M →∙ A) → Type₀
        Preserves t = (x : S₊ (suc m)) (y : S₊ n) →
          fst h (fst t x ∙ fst v y) ≡ fst h (fst t x) ∙ fst h (fst v y)

        abstract
          preserves : (t : M →∙ A) → S.∣ t ∣₂ ≡ u → T.∥ Preserves t ∥₁
          preserves t r = T.map (λ p x y → recover _ _
            (cong (λ k → fst (fst k x) y) p))
            (Iso.fun (S.PathIdTrunc₀Iso {a = difference ∘∙ t} {b = pt (M →∙ F ∙)})
              (cong (fst (π'∘∙Hom m difference)) r ∙ kills difference))

-- Fixing one argument of a reduced pairing gives a map of this
-- type after three suspensions of the output. Every such map kills
-- the adjoint of the lower quaternionic coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (idGroupIso; compGroupIso; GroupIso→GroupEquiv; compGroupEquiv)
open import StableStems.Vanishing using (fifth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.FourthStem using (q)
open import MarkedSixth using (sixth-stem)
open import PrimaryFactor using (d; equation)
import Cubical.HITs.SetTruncation as S
import PrimaryBoundary
import JamesRimPrimaryLift as J
import AdditiveAdjunction

private
  S⁸ = S₊∙ 8
  up : (k n : ℕ) → ℕ
  up zero n = n
  up (suc k) n = up k (suc n)

  descent : (k n : ℕ) → GroupIso (π'Gr (up k n) S⁸) (π'Gr n ((Ω^ k) S⁸))
  descent zero n = idGroupIso
  descent (suc k) n = compGroupIso (descent k (suc n))
    (AdditiveAdjunction.On.At.adj ((Ω^ k) S⁸) n)

  Z = (Ω^ 6) S⁸
  A = π'Gr 7 Z
  chart = compGroupEquiv (sixth-stem 0) (GroupIso→GroupEquiv (descent 6 7))
  e = fst (descent 9 3)

  abstract
    vanish : (x : π' 4 ((Ω^ 9) S⁸)) → x ≡ 1π' 4
    vanish x = sym (Iso.sec e x) ∙ cong (Iso.fun e)
      (isContr→isProp (fifth-stem 1) (Iso.inv e x) (Iso.inv e (1π' 4))) ∙ Iso.sec e _

adjoint = fst J.adjoint d
abstract
  killed : (k : Ω (S₊∙ 3) →∙ (Ω^ 9) S⁸) → fst (π'∘∙Hom 4 k) adjoint ≡ 1π' 5
  killed k = JamesEvenRestriction.On.annihilate Z k vanish
    (Chart.period 1 A chart) d (fst PrimaryBoundary.W.E S.∣ q ∣₂) equation

-- Every pointed map ΩS³ → Ω⁴S⁸ preserves the two-letter product
-- on the adjoint of d and any second spherical input of degree five.
private module Pair = JamesPairAction.On (S₊∙ 3) ((Ω^ 3) S⁸) 4 5 adjoint
module Product (h : Ω (S₊∙ 3) →∙ (Ω^ 4) S⁸) (v : S₊∙ 5 →∙ Ω (S₊∙ 3)) where
  open Pair.For killed h v public using (Preserves; preserves)
