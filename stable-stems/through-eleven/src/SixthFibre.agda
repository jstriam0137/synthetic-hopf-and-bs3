{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthFibre where

private
  module TripleCollapse where
    -- Two distinct coefficients over ℤ/3 have the same triple. Carry
    -- these witnesses through the suspension adjunction in each degree.
    open import Cubical.Foundations.Prelude hiding (lower; lift)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Bool using (true; false)
    open import Cubical.Data.Nat using (ℕ; suc; zero)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.HITs.S1 using (base; loop)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (sphereFunIso)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupHom)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
    open import Cubical.Homotopy.EilenbergMacLane.Properties
      using (Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ; EMFun-EM→ΩEM+1; inducedFun-EM; inducedFun-EM0ₖ)
    open import Cubical.ZCohomology.Base using (coHomK-ptd)
    open import CyclicSections using (Equalized)

    private
      reflect : (n : ℕ) {Y : Pointed₀} {Z : Type₀} (d : typ Y → Z)
        (u v : S₊∙ n →∙ Ω Y) → ((x : S₊ n) → cong d (fst u x) ≡ cong d (fst v x))
        → d ∘ fst (Iso.fun (sphereFunIso {A = Y} n) u) ≡ d ∘ fst (Iso.fun (sphereFunIso n) v)
      reflect zero d u v e = funExt λ { base → refl ; (loop i) j → e false j i }
      reflect (suc n) d u v e = funExt λ { north → refl ; south → refl ; (merid x i) j → e x j i }

    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤAbGroup/_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Nat.Properties using (snotz)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Foundations.Isomorphism using (isoFunInjective)
    import TripleEM
    import TorsionRestriction

    A = ℤAbGroup/ 3
    open TripleEM.On A using (triple)
    open TorsionRestriction.On A using (triple-zero; triple-loop)

    private
      Sphere : ℕ → Type₀
      Sphere n = S₊∙ n →∙ EM∙ A n

      module At (n : ℕ) where
        e = Iso-EM-ΩEM+1 {G = A} n
        a = sphereFunIso {A = EM∙ A (suc n)} n

        loop-map : Sphere n → S₊∙ n →∙ Ω (EM∙ A (suc n))
        fst (loop-map f) x = Iso.fun e (fst f x)
        snd (loop-map f) = cong (Iso.fun e) (snd f) ∙ EM→ΩEM+1-0ₖ n

        up : Sphere n → Sphere (suc n)
        up f = Iso.fun a (loop-map f)

        inject : (f g : Sphere n) → up f ≡ up g → f ≡ g
        inject f g p = →∙Homogeneous≡ (isHomogeneousEM {G = A} n) (funExt λ x →
          isoFunInjective e _ _ (cong (λ u → fst u x) (isoFunInjective a _ _ p)))

        collapse : (f g : Sphere n) → triple n ∘ fst f ≡ triple n ∘ fst g
          → triple (suc n) ∘ fst (up f) ≡ triple (suc n) ∘ fst (up g)
        collapse f g p = reflect n (triple (suc n)) (loop-map f) (loop-map g) λ x →
          transport (λ i → triple-loop n (fst f x) (~ i) ≡ triple-loop n (fst g x) (~ i))
            (cong (Iso.fun e) (funExt⁻ p x))

      mark : (n : ℕ) → fst A → Sphere n
      fst (mark zero x) true = 0 , tt
      fst (mark zero x) false = x
      snd (mark zero x) = refl
      mark (suc n) x = At.up n (mark n x)

      diff : (n : ℕ) → ¬ (mark n (1 , tt) ≡ mark n (0 , tt))
      diff zero p = snotz (cong (λ z → fst (fst z false)) p)
      diff (suc n) p = diff n (At.inject n _ _ p)

      agree : (n : ℕ) → triple n ∘ fst (mark n (1 , tt)) ≡ triple n ∘ fst (mark n (0 , tt))
      agree zero = funExt λ { false → refl ; true → refl }
      agree (suc n) = At.collapse n _ _ (agree n)

    lift : (n : ℕ) → fst A → coHomK-ptd (suc n) →∙ EM∙ A (suc n)
    fst (lift n x) = Tr.rec (hLevelEM A (suc n)) (fst (mark (suc n) x))
    snd (lift n x) = snd (mark (suc n) x)

    abstract
      distinct : (n : ℕ) → ¬ (lift n (1 , tt) ≡ lift n (0 , tt))
      distinct n p = diff (suc n) (cong (λ u → fst u ∘ Tr.∣_∣ₕ , snd u) p)
      equal : (n : ℕ) → triple (suc n) ∘ fst (lift n (1 , tt)) ≡ triple (suc n) ∘ fst (lift n (0 , tt))
      equal n = funExt (Tr.elim (λ z → isOfHLevelPath _ (hLevelEM A (suc n)) _ _) (funExt⁻ (agree (suc n))))

-- The second fibre has precisely one group of order three in its
-- first possible dimension. No assertion about its projection to S⁶
-- is needed for this computation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.ZCohomology.Base using (coHomK)
open import StableStems.Vanishing using (fifth-stem)
open import SevenRestriction using (encode; u; letter; one)
open import SevenFibreHopf using (module Source)
import SevenRestriction as R
import SevenColumns
import SevenColumnsTest as Test
import SixLetterObstruction
import TorsionDetection
import TorsionRestriction
import SevenFibre
import JamesWordClasses
import JamesCupLift
import CyclicThree
import CyclicRestriction
import CyclicDetection
import SixLetterCyclic
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Algebra.Group.Morphisms using (isInIm; isSurjective; Ker; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom; isPropIsInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (finite-cover-bound)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Foundations.Equiv using (fiber)
open import FibreCohomology using (down)
open import SixFibreDetection using (detect)
import CyclicTests
import TripleCriterion
private module L₀ = TripleCollapse
import SixColumnFailure
open import Cubical.Data.Nat.Base using (ℕ; suc)
open IsGroupHom

private
  module W = JamesWordClasses.At 4
  module Cup = JamesCupLift.At 4
  X = S₊∙ 6
  B = π'Gr 15 X

E₆ = suspMapπ'Hom {A = S₊∙ 6} 15

private
  module Generate (G : Cubical.Algebra.Group.Base.Group₀) (f : GroupHom (ℤGroup/ 3) G)
    (s : isSurjective f) (nz : ¬ isContr (fst G)) where
    module G = GroupStr (snd G)

    first : ¬ (fst f (1 , tt) ≡ G.1g)
    first p = nz (G.1g , λ x → T.rec (G.is-set _ _) (λ { (v , t) → sym (null v) ∙ t }) (s x))
      where
      null : (i : fst (ℤGroup/ 3)) → fst f i ≡ G.1g
      null (0 , _) = pres1 (snd f)
      null (1 , _) = p
      null (2 , _) = pres· (snd f) (1 , tt) (1 , tt) ∙ cong₂ G._·_ p p ∙ G.·IdR _
      null (Cubical.Data.Nat.Base.suc (Cubical.Data.Nat.Base.suc (Cubical.Data.Nat.Base.suc _)) , ())

    module Check = CyclicTests.Test.For 2 (1 , tt) (1 , tt) tt f first first
    chart : GroupEquiv (ℤGroup/ 3) G
    chart = Check.chart (finite-cover-bound (fst f) s)

  abstract
    along : {X Y : Type₀} (e : X ≃ Y) (f : X → coHomK 12) (g : Y → coHomK 12) →
      S.∣ f ∘ invEq e ∣₂ ≡ S.∣ g ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∘ fst e ∣₂
    along e f g p = cong S.∣_∣₂ (funExt λ x → cong f (sym (retEq e x)))
      ∙ cong (S.map (_∘ fst e)) p

    vanishing : isContr (π' 17 (Ω (S₊∙ 13)))
    vanishing = isOfHLevelRetractFromIso 0 (S.setTruncIso (botᵣIso {A = S₊∙ 12} 17)) (fifth-stem 6)

module On (h : Cup.James) (p : Cup.Agreement encode u h) where
    abstract
      pulls : S.∣ u ∘ fst h ∣₂ ≡ S.∣ W.quadratic ∘ fst encode ∣₂
      pulls = along encode (u ∘ fst h) W.quadratic
        (Test.two (u ∘ fst h ∘ invEq encode) W.quadratic
          (λ x y → snd p x y ∙ sym (W.two x y)))

    module D = SevenFibre.On h (fst p) (SevenColumns.On.embedding h pulls)
    module F = D.F
    module G = D.G
    adj = fst (Source.adj 15)
    project = F.fib→A 15
    include = G.A→B 15
    H = π'Gr 15 G.fib
    A = Group→AbGroup H (π'-comm 14 {A = G.fib})
    module R' = TorsionRestriction.On A

    abstract
      bound : R'.At.Bound 16 G.fib
      bound = R'.At.fibre 16 (fst D.j) (isConnectedSubtr 3 4 D.first)
        (R.restriction (fst h) refl (fst D.j) (λ _ → refl) A 16
          (SevenColumns.On.embedding h pulls A))
        (SixLetterObstruction.On.restriction h pulls A (fst D.j) (λ _ → refl))
        (pt F.fib) (pt G.fib)

      period : (x : fst H) → pos 3 ℤ[ H ]· x ≡ 1π' 16
      period = TorsionDetection.With.annihilate A 15 G.fib (isConnectedSubtr 3 8 D.second)
        D.acyclic bound idGroupHom

    module L = CyclicThree.On.Period A period
    module C = CyclicRestriction.On A (fst A) L.B L.q
    module M = CyclicDetection.With A (fst A) L.B L.q

    abstract
      cyclic : C.At.Bound 16 G.fib
      cyclic = C.At.fibre 16 (fst D.j) (isConnectedSubtr 3 4 D.first)
        (λ Y → R.restriction (fst h) refl (fst D.j) (λ _ → refl) Y 16
          (SevenColumns.On.embedding h pulls Y))
        (SixLetterCyclic.On.restriction h pulls A (fst A) L.B L.q L.all (fst D.j) (λ _ → refl))
        (pt F.fib) (pt G.fib)

      generates : T.∥ Σ[ a ∈ fst H ] isSurjective (L.powers a) ∥₁
      generates = T.map (λ { (a , w) → a , L.onto a w })
        (M.annihilate 15 G.fib (isConnectedSubtr 3 8 D.second) D.acyclic cyclic idGroupHom)

      connected : isConnected 17 (typ G.fib)
      connected = raise 14 (raise 13 (raise 12 (raise 11 (raise 10 (raise 9 D.second ten)
        eleven) D.twelve) D.thirteen) D.fourteen) D.fifteen
        where
        raise : (n : ℕ) → isConnected (suc (suc n)) (typ G.fib) → isContr (π' (suc n) G.fib)
          → isConnected (suc (suc (suc n))) (typ G.fib)
        raise = TripleCriterion.higher G.fib
        ten : isContr (π' 10 G.fib)
        ten = detect 9 G.fib (isConnectedSubtr 3 8 D.second)
          (λ Y → down Y 10 (down Y 11 (down Y 12 (down Y 13 (down Y 14 (D.acyclic Y))))))
        eleven : isContr (π' 11 G.fib)
        eleven = detect 10 G.fib (isConnectedSubtr 3 8 D.second)
          (λ Y → down Y 11 (down Y 12 (down Y 13 (down Y 14 (D.acyclic Y)))))

      nontrivial : ¬ isContr (fst H)
      nontrivial c = SixColumnFailure.On.At.failure h pulls L₀.A
        (L₀.lift 17 (1 , tt)) (L₀.lift 17 (0 , tt)) (L₀.distinct 17) (L₀.equal 17)
        (fst D.j) (λ _ → refl) (isConnectedSubtr 3 4 D.first)
        (subst (λ z → isConnected 18 (fiber (fst D.j) z)) (sym (snd D.j))
          (TripleCriterion.higher G.fib 15 connected c))

      chart : T.∥ GroupEquiv (ℤGroup/ 3) H ∥₁
      chart = T.map (λ { (a , s) → Generate.chart H (L.powers a) s nontrivial }) generates
