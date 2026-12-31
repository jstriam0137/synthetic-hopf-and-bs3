{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeMatchRule where

-- The only motions required upstairs are two binary shifts
-- and a function of v. The degree-50 change on the original
-- space is retained for comparing the fourth nullhomotopies.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeMovement where
  -- The only motions required upstairs are two binary shifts
  -- and a function of v. The degree-50 change on the original
  -- space is retained for comparing the fourth nullhomotopies.

  private module EMReadingOnLine where
    -- A cohomological line bound suffices to realize a loop by
    -- one of two representative maps. The maps need not be pointed.
    open IsGroupHom
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import ProbeComparisonRanks using (Line)
    open import PointwiseAdem using (E)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
    open import R43Fold using (scale)
    import R43FoldClasses as Classes
    import EMTrackClass

    module On {B W : Pointed₀} (d : ℕ) (l : W →∙ B) where
      module A = EMTrackClass.At ℤ/2 d using (n; class; pointed; natural)
      open A using (n)
      module Map (u : typ B → E n) where
        z = A.class B u
        abstract
          realizes : (x : W →∙ K n) → coHomFun∙ n l z ≡ ∣ x ∣₂ →
            T.∥ ((w : typ W) → u (fst l w) ≡ fst x w) ∥₁
          realizes x t = T.map funExt⁻ (Classes.On.In.compare W d (λ w → u (fst l w)) (fst x)
            (A.natural l u ∙ t ∙ sym (A.pointed W x)))

          read : (x : W →∙ K n) → Line ∣ x ∣₂ (coHomFun∙ n l z) →
            T.∥ Σ[ b ∈ Bool ] ((w : typ W) → u (fst l w) ≡ scale n (fst x w) b) ∥₁
          read x = T.rec T.squash₁ λ where
            (inl p) → T.map (false ,_) (realizes (const∙ _ _) p)
            (inr p) → T.map (true ,_) (realizes x p)

          silent : (e : (w : typ W) → u (fst l w) ≡ 0ₖ n) → coHomFun∙ n l z ≡ 0ₕ∙ n
          silent e = sym (A.natural l u) ∙ cong (A.class W) (funExt e) ∙ A.pointed W (const∙ _ _)
        module Restrict {W′ : Pointed₀} (p : W′ →∙ W) where
          eval = coHomFun∙ {G = ℤ/2} n p
          abstract
            same : (b : typ W → E n) → eval (coHomFun∙ n l z) ≡ eval (A.class W b) →
              T.∥ ((w : typ W′) → u (fst l (fst p w)) ≡ b (fst p w)) ∥₁
            same b h = T.map funExt⁻ (Classes.On.In.compare W′ d
              (λ w → u (fst l (fst p w))) (λ w → b (fst p w))
              (A.natural p (λ w → u (fst l w)) ∙ cong eval (A.natural l u) ∙ h ∙ sym (A.natural p b)))

            transfer : {B′ : Pointed₀} (j : B′ →∙ B) (v : W →∙ B′) →
              eval (coHomFun∙ n l z) ≡ eval (coHomFun∙ n v (coHomFun∙ n j z)) →
              T.∥ ((w : typ W′) → u (fst l (fst p w)) ≡ u (fst j (fst v (fst p w)))) ∥₁
            transfer j v h = same (λ w → u (fst j (fst v w)))
              (h ∙ cong eval (sym (A.natural v (λ y → u (fst j y))
                ∙ cong (coHomFun∙ n v) (A.natural j u))))

  open IsGroupHom
  open import Cubical.Data.Sum.Base using (inl; inr)
  open import ProbeComparisonRanks using (Line)
  open import PointwiseAdem using (E)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import R43Fold using (scale)
  import EMTrackClass
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import MarkedHighNull using (B)
  import MarkedSecondLayer as Layer
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  module Read = EMReadingOnLine using (module On)
  import ProbeMatchDecode as Decode

  Move = Bool × Bool × (E 51 → E 58)
  module With {U⁺ W W′ : Pointed₀} (to-U : W →∙ U⁺) (line : W →∙ B)
      (restrict : W′ →∙ W) (X V : U⁺ →∙ K 51) (Y : U⁺ →∙ K 52)
      (χ : W →∙ K 47) where
    j : K 51 →∙ B
    j = (λ y → pt MarkedHighNull.Z , y) , refl
    module By (t : Move) where
      m4 : typ U⁺ → E 51
      m4 u = scale 51 (fst X u) (fst t)
      m5 : typ U⁺ → E 52
      m5 u = scale 52 (fst Y u) (fst (snd t))
      m6 : typ U⁺ → E 58
      m6 u = snd (snd t) (fst V u)

    module Given
        (low : (z : fst (H B 50)) → Line (SqRed⁺ 47 3 ∣ χ ∣₂) (coHomFun∙ 50 line z))
        (middle : (z : fst (H B 51)) → coHomFun∙ 51 j z ≡ 0ₕ∙ 51 → Line ∣ X ∘∙ to-U ∣₂ (coHomFun∙ 51 line z))
        (next : (z : fst (H B 52)) → Line ∣ Y ∘∙ to-U ∣₂ (coHomFun∙ 52 line z))
        (first-thin : coHomFun∙ 50 restrict (SqRed⁺ 47 3 ∣ χ ∣₂) ≡ 0ₕ∙ 50)
        (last-thin : (z : fst (H B 58)) → coHomFun∙ 58 restrict (coHomFun∙ 58 line z) ≡
          coHomFun∙ 58 restrict (coHomFun∙ 58 (V ∘∙ to-U) (coHomFun∙ 58 j z))) where
      module Over (d3 : typ B → E 50) (d4 : typ B → E 51) (d5 : typ B → E 52) (d6 : typ B → E 58) where
        Track3 = Σ[ a ∈ Bool ] ((w : typ W) → d3 (fst line w) ≡ scale 50 (Sq⁺ 47 3 (fst χ w)) a)
        First = (w : typ W′) → d3 (fst line (fst restrict w)) ≡ 0ₖ 50
        Data : Move → Type
        Data t = Track3 × First ×
          ((w : typ W) → d4 (fst line w) ≡ By.m4 t (fst to-U w)) ×
          ((w : typ W) → d5 (fst line w) ≡ By.m5 t (fst to-U w)) ×
          ((w : typ W′) → d6 (fst line (fst restrict w)) ≡ By.m6 t (fst to-U (fst restrict w)))
        private
          module A = Read.On.Map 49 line d3 using (read; z; module Restrict)
          module D = Read.On.Map 50 line d4 using (read; z)
          module E₅ = Read.On.Map 51 line d5 using (read; z)
          module F = Read.On.Map 57 line d6 using (z; module Restrict)
          abstract
            first : T.∥ Track3 ∥₁
            first = A.read (Sq⁺∙ 47 3 ∘∙ χ) (low A.z)
            zero-on-test : T.∥ First ∥₁
            zero-on-test = T.map (λ h → h) (A.Restrict.same restrict (λ _ → 0ₖ 50)
              (T.rec (squash₂ _ _) (λ where
                (inl p) → cong (coHomFun∙ 50 restrict)
                  (p ∙ sym (EMTrackClass.At.pointed ℤ/2 49 W (const∙ _ _)))
                (inr p) → cong (coHomFun∙ 50 restrict) p ∙ first-thin
                  ∙ sym (cong (coHomFun∙ 50 restrict) (EMTrackClass.At.pointed ℤ/2 49 W (const∙ _ _))
                    ∙ pres1 (snd (coHomHom∙ 50 restrict)))) (low A.z)))

        Pin = (v : E 51) → d4 (fst j v) ≡ 0ₖ 51
        abstract
          choose : T.∥ Pin ∥₁ → T.∥ Σ[ t ∈ Move ] Data t ∥₁
          choose h = T.map2 (λ { (v , e) ((i , x) , (k , y) , g) →
            (i , k , (λ u → d6 (fst j u))) , v , e , x , y , g })
            (T.map2 _,_ first zero-on-test)
            (T.map2 _,_
              (D.read (X ∘∙ to-U) (middle D.z (T.rec (squash₂ _ _)
                (Read.On.Map.silent 50 j d4) h)))
              (T.map2 _,_ (E₅.read (Y ∘∙ to-U) (next E₅.z))
                (F.Restrict.transfer restrict j (V ∘∙ to-U) (last-thin F.z))))

      module Along (l : B →∙ Ω Layer.H) (p q : Decode.At-line.Match l) where
        module A = Decode.At-line.Pair l p q using (d3; d4; d5; d6; Pin; pinned)
        module D = Over A.d3 A.d4 A.d5 A.d6 using (Data; choose)
        open D public using (Data)
        abstract
          obtain : A.Pin → T.∥ Σ[ t ∈ Move ] Data t ∥₁
          obtain s = D.choose (A.pinned s)

open IsGroupHom
import MarkedHighNull
import ProbeMatchClasses as Test
open import ProbeWideMark using (to-U)
open import ProbeWideTail using (line)
open import ProbeProjectiveRestriction using (restrict)
open import PointwiseProbeNull using (module P)

module R = ProbeMovement
open R public using (Move)
module A = R.With to-U line restrict Test.X Test.V Test.Y Test.χ using (module By; module Given)
open A public using (module By)
open A.Given Test.low Test.middle Test.next Test.first-thin Test.last-thin public
  using (module Over; module Along)
