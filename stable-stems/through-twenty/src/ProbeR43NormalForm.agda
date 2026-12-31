{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43NormalForm where

-- The primary parts on G and both boundary coefficients are data,
-- even when the solution is initially known only propositionally.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import SuspendedProjectiveClass using (K)

private module R43NormalForm where
  -- Read the two transgressive coefficients in triangular order.
  -- The contribution of ι in the second entry is already determined
  -- by the first entry. Cancel it before reading Sq¹ τ.

  private module BoundaryCoordinate where
    -- A nonzero transgression distinguishes the two cosets of any
    -- injective family of permanent classes in the stable range.
    open import Cubical.Data.Bool using (Bool; false; true)
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Nat.Order using (_≤_)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
    open import AdamsTerms using (H; module At)
    open import Cubical.Homotopy.Connected using (isConnected)
    open IsGroupHom

    open import Cubical.Foundations.Equiv using (retEq)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Data.Empty using (rec)
    open import FibreBinaryBoundary using (scale; module On)
    import StableFiberCohomology as LES

    module Along (k : ℕ) {D Y : Pointed₀} (f : D →∙ Y)
        (low : isConnected (2 + k) (typ D)) (high : isConnected (3 + k) (typ Y)) where
      open On f using (W; module N; module AtDegree)
      module A = LES.At k f low high using (module Range; limit)
      module In (n : ℕ) (bound : suc n ≤ A.limit)
          {V : AbGroup ℓ-zero} (h : AbGroupHom V (H W n)) (mono : isInjective h)
          (zero : (x : fst V) → N.Boundary n (fst h x) (0ₕ∙ (suc n)))
          (u : fst (H W n)) (a : fst (H Y (suc n))) (δ : N.Boundary n u a)
          (live : ¬ (a ≡ 0ₕ∙ (suc n))) where
        module L = A.Range ℤ/2 n bound using (module D; module High)
        module B = AtDegree n using (by; plus)
        module C = AbGroupStr (snd (H Y (suc n)))
        module R = AbGroupStr (snd (H W n))
        combine : fst V → Bool → fst (H W n)
        combine x i = fst h x R.+ scale W n u i
        private
          coefficient = scale Y (suc n) a
          unique : (i j : Bool) → coefficient i ≡ coefficient j → i ≡ j
          unique false false _ = refl
          unique true true _ = refl
          unique false true p = rec (live (sym p))
          unique true false p = rec (live p)
          abstract
            transgress : (x : fst V) (i : Bool) → N.Boundary n (combine x i) (coefficient i)
            transgress x i = subst (N.Boundary n (combine x i)) (C.+IdL (coefficient i))
              (B.plus (zero x) (B.by δ i))
        abstract
          cancel : (x y z : fst (H W n)) → x R.+ z ≡ y R.+ z → x ≡ y
          cancel x y z e = sym (R.+IdR _) ∙ cong (x R.+_) (sym (At.red-two W n z))
            ∙ R.+Assoc _ _ _ ∙ cong (R._+ z) e ∙ sym (R.+Assoc _ _ _)
            ∙ cong (y R.+_) (At.red-two W n z) ∙ R.+IdR _

          read : (x y : fst V) (i j : Bool) → combine x i ≡ combine y j → (x ≡ y) × (i ≡ j)
          read x y i j p = isInjective→isMono h mono (cancel (fst h x) (fst h y) _
            (p ∙ cong (combine y) (sym same))) , same
            where
            same : i ≡ j
            same = unique i j (sym (retEq (fst L.High.iso) (coefficient i)) ∙ cong L.High.down
              (transgress x i ∙ cong (fst L.D.connecting) p ∙ sym (transgress y j))
              ∙ retEq (fst L.High.iso) (coefficient j))

  private module R43LowLetters where
    -- The first two boundary coefficients can be read successively.
    -- The second one uses Sq¹ Sq² Sq¹ = Sq³ Sq¹.

    private module R43LowNonzero where
      -- A witness to nonvanishing is the corresponding coefficient in
      -- the admissible basis, evaluated after Adem reduction.
      open import Cubical.Data.Bool using (Bool; false; true; true≢false)
      open import Cubical.Relation.Nullary using (¬_)
      open import Cubical.HITs.SetTruncation using (∣_∣₂)
      open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
      open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
      open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
      open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
      open import SteenrodCoefficient using (module Window)
      import SingleEMBasis
      open IsGroupHom

      u51 = ∣ idfun∙ (K 51) ∣₂

      abstract
        detected : ¬ (SqRed⁺ 52 3 (SqRed⁺ 51 1 u51) ≡ 0ₕ∙ 55)
        detected z = true≢false (sym (E.compute 2 word tt) ∙ sym (E.project word refl)
          ∙ cong (fst (fst test)) (transportRefl (SqRed⁺ 52 3 (SqRed⁺ 51 1 u51)) ∙ z)
          ∙ pres1 (snd (fst test)))
          where
          module A = Window 50 4
          word : Word
          word = 3 ∷ 1 ∷ []
          value : Word → Bool
          value (3 ∷ 1 ∷ []) = true
          value _ = false
          test : Σ[ χ ∈ A.Test ] A.Acts χ value
          test = A.extend (SingleEMBasis.Window.extend 50 4 (46 , refl)) value
          module E = A.Read (fst test) value (snd test)

    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
    open import AdamsTerms using (module At)
    open IsGroupHom

    open import Cubical.Relation.Nullary using (¬_)
    open import ProbeCalibratedBasis using (Y; top; q₃)
    import ProbeAdem

    second = SqRed⁺ 54 1 top
    private
      insert : K 51 →∙ Y
      insert = (λ x → x , pt (K 53) , pt (K 59)) , refl

    abstract
      high : ¬ (second ≡ 0ₕ∙ 55)
      high e = R43LowNonzero.detected
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
          ∙ cong (coHomFun∙ 55 insert) (sym (ProbeAdem.Rotation.first-two Y ∣ q₃ ∣₂) ∙ e)
          ∙ pres1 (snd (coHomHom∙ 55 insert)))

      low : ¬ (top ≡ 0ₕ∙ 54)
      low e = high (cong (SqRed⁺ 54 1) e ∙ pres1 (snd (SqRed⁺Hom 54 1)))

  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import AdamsTerms using (H; module At)
  open import Cubical.Homotopy.Connected using (isConnected)
  open IsGroupHom

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.HLevels using (isProp×)
  open import Cubical.Data.Sigma using (Σ≡Prop; ΣPathP)
  open import ProbeCalibratedBasis using (Y; top; R)
  open import FibreBinaryBoundary using (scale; module On)

  import FibreBoundaryNaturality as Natural

  module Over {D G : Pointed₀} (f : D →∙ Y) (s : fiber∙ f →∙ G)
      (low : isConnected 42 (typ D)) (high : isConnected 43 (typ Y))
      (τ : fst (H (fiber∙ f) 53)) (ι : fst (H (fiber∙ f) 54))
      (δ : Natural.Over.Boundary f 53 τ top)
      (mono₁ : isInjective (coHomHom∙ {G = ℤ/2} 53 s))
      (mono₂ : isInjective (coHomHom∙ {G = ℤ/2} 54 s))
      (zero₁ : (x : fst (H G 53)) → Natural.Over.Boundary f 53 (coHomFun∙ 53 s x) (0ₕ∙ 54))
      (zero₂ : (y : fst (H G 54)) → Natural.Over.Boundary f 54 (coHomFun∙ 54 s y) (0ₕ∙ 55)) where
    open On f using (W; module N)
    private
      module A = BoundaryCoordinate.Along 40 f low high using (module In)
      module L = A.In 53 (28 , refl) (coHomHom∙ 53 s) mono₁ zero₁ τ top δ R43LowLetters.low using (read)
      module M = A.In 54 (27 , refl) (coHomHom∙ 54 s) mono₂ zero₂
        (SqRed⁺ 53 1 τ) R43LowLetters.second (N.square 53 1 τ top δ) R43LowLetters.high using (cancel; combine; read)
      module B = AbGroupStr (snd (H W 54))
    α : fst (H G 53) → Bool → fst (H W 53)
    α x i = coHomFun∙ 53 s x +ₕ∙ scale W 53 τ i
    β : fst (H G 54) → Bool → Bool → fst (H W 54)
    β y j i = coHomFun∙ 54 s y +ₕ∙ (scale W 54 (SqRed⁺ 53 1 τ) j +ₕ∙ scale W 54 ι i)

    Data = fst (H G 53) × fst (H G 54) × Bool × Bool
    Describes : fst (H W 53) → fst (H W 54) → Data → Type
    Describes a b (x , y , i , j) = (α x i ≡ a) × (β y j i ≡ b)
    Form : fst (H W 53) → fst (H W 54) → Type
    Form a b = Σ Data (Describes a b)
    abstract
      unique : (a : fst (H W 53)) (b : fst (H W 54)) → isProp (Form a b)
      unique a b ((x , y , i , j) , p , q) ((x′ , y′ , i′ , j′) , p′ , q′) =
        Σ≡Prop {B = Describes a b}
          (λ _ → isProp× (AbGroupStr.is-set (snd (H W 53)) _ _) (B.is-set _ _))
          {u = ((x , y , i , j) , p , q)} {v = ((x′ , y′ , i′ , j′) , p′ , q′)}
          (ΣPathP (fst left , ΣPathP (fst right , ΣPathP (snd left , snd right))))
        where
        left : (x ≡ x′) × (i ≡ i′)
        left = L.read x x′ i i′ (p ∙ sym p′)
        right : (y ≡ y′) × (j ≡ j′)
        right = M.read y y′ j j′ (M.cancel (M.combine y j) (M.combine y′ j′) (scale W 54 ι i)
          (sym (B.+Assoc _ _ _) ∙ q ∙ sym q′ ∙ cong (β y′ j′) (sym (snd left)) ∙ B.+Assoc _ _ _))

open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open IsGroupHom

open import ProbeRotationColumns using (expression)
open import ProbeR43Fibre using (τ; ι; boundary₁; module A)
open A using (W; f; to-X; r)
open import ProbeR43Primary using (source)
open import TowerProbe using (G)
open import TowerProbeComparison using (g)
open import FibreBinaryBoundary using (scale; module On)
open import ChosenProbe using (c; reads)
open import ProbeR43Complement using (first; second; agrees₁; agrees₂; mono₁; mono₂)

import ProbePlusComparison
import ProbeJointChoice
import ProbeR43Solution as Old
private
  module D = ProbePlusComparison.On (c , reads) using (middle)
  module B = On f using (module AtDegree; module N)
  abstract
    zero-at : (n : ℕ) (x : fst (H G n)) → B.N.Boundary n (coHomFun∙ n source x) (0ₕ∙ (suc n))
    zero-at n x = subst (λ u → B.N.Boundary n (coHomFun∙ n u x) (0ₕ∙ (suc n)))
      (∘∙-assoc g to-X r) (B.AtDegree.ground n (g ∘∙ to-X) x)
module Normal = R43NormalForm.Over f source (isConnectedSubtr 42 4 D.middle) ProbeJointChoice.connected
  τ ι boundary₁ mono₁ mono₂ (zero-at 53) (zero-at 54) using (Data; Describes; Form; unique; α; β)
open Normal public using (α; β; Data; Describes; Form; unique)

abstract
  canonical : (a : fst (H W 53)) (b : fst (H W 54)) → expression {W} a b ≡ 0ₕ∙ 60 → Form a b
  canonical a b eq = T.rec (unique a b) go (Old.reduce a b eq)
    where
    go : Old.Form a b → Form a b
    go (x , y , i , j , p , q) = (fst first x , fst second y , i , j) ,
      (cong (_+ₕ∙ scale W 53 τ i) (agrees₁ x) ∙ p) ,
      (cong (_+ₕ∙ (scale W 54 (SqRed⁺ 53 1 τ) j +ₕ∙ scale W 54 ι i)) (agrees₂ y) ∙ q)
