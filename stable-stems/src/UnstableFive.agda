{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableFive where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr; rec)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.JamesFibre as F
import StemSeven.JamesStage as Stage
import StemSeven.JamesEta as Eta
open import StemSeven.JamesEta using (η₇)
open import StemSeven.JamesFourth using (E₄; first-onto)
open import StemSeven.LowerRims using (module A; module B)
open import StemSeven.SquareTests using (η²; η₈; onto-A)
open import StemSeven.SquareTests using (Four)
open import StemSeven.RimRunSquare using (by)
open import StemSeven.RimRunFive using (necessary)
import StemSeven.RimRunQuaternion as R
import StemSeven.JamesCoordinates as J
import UnstableQuaternion as Q

module Given (q : F.Map) (chart : F.Chart q) (boundary : Eta.On.BoundaryTest q)
  (four : Four) (eight : (x : π' 8 (S₊∙ 3)) →
    T.∥ (x ≡ 1π' 8) ⊎ (x ≡ R.On.product q chart) ∥₁)
  (first : GroupEquiv (ℤGroup/ 2) (π'Gr 7 (S₊∙ 7)))
  (first-at-one : fst (fst first) (1 , tt) ≡ ST.∣ η₇ ∣₂)
  (second : GroupEquiv (ℤGroup/ 2) (π'Gr 8 (S₊∙ 7))) where

  private
    open IsGroupHom
    module H = R.On q chart
    module V = H.V
    module U = H.U
    module S = Stage.At 2
    module W = S.InDegree 8

    -- A surjection annihilating the suspended summand restricts to a
    -- surjection on the quaternionic summand.
    module Descend (n : ℕ) {G : Group₀} where
      open J.On q chart n using (D₃; E) renaming (A to Target)
      open Q.Given q chart n using (post; splitting; formula)
      module M = GroupStr (snd G)
      abstract
        descend : (f : GroupHom Target G) → isSurjective f →
          ((x : fst D₃) → isInKer f (fst E x)) → isSurjective (compGroupHom post f)
        descend f onto kill y = T.map (λ { (a , p) →
          let z = invEq (fst splitting) a
              b = fst post (fst z)
              d = fst E (snd z)
          in fst z , sym (M.·IdR _) ∙ cong (fst f b M.·_) (sym (kill (snd z)))
            ∙ sym (pres· (snd f) b d) ∙ cong (fst f)
              (sym (formula (fst z) (snd z)) ∙ secEq (fst splitting) a) ∙ p }) (onto y)

    f = compGroupHom (V.Q.A→B 7) E₄
    g = H.composite

    abstract
      -- The nonzero suspended class is precisely the James rim class.
      rim-zero : isInKer A.E (fst B.column ST.∣ η² ∣₂)
      rim-zero = sym (W.realize-bottom (fst B.column ST.∣ η² ∣₂)) ∙ cong (fst W.realize)
        (S.Q.Im-fib→A⊂Ker-A→B 8 _ T.∣ fst B.post ST.∣ η² ∣₂ , refl ∣₁)
        ∙ pres1 (snd W.realize)

      killed : (x : π' 8 (S₊∙ 3)) → isInKer A.E (fst U.E x)
      killed x = T.rec (ST.squash₂ _ _) (λ
        { (inl p) → cong (fst A.E) (cong (fst U.E) p ∙ pres1 (snd U.E)) ∙ pres1 (snd A.E)
        ; (inr p) → cong (fst A.E) (cong (fst U.E) p ∙ sym H.column) ∙ rim-zero }) (eight x)

      two-cases : {G : Group₀} (e : GroupEquiv (ℤGroup/ 2) G) (a : fst G) →
        fst (fst e) (1 , tt) ≡ a → (x : fst G) → (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ a)
      two-cases {G} e a mark x = read (invEq (fst e) x) (secEq (fst e) x)
        where
        read : (u : fst (ℤGroup/ 2)) → fst (fst e) u ≡ x →
          (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ a)
        read (0 , _) p = inl (sym p ∙ pres1 (snd e))
        read (1 , _) p = inr (sym p ∙ mark)
        read (suc (suc n) , t) _ = Empty.rec t

      cases : (x : π' 8 (S₊∙ 7)) → (x ≡ 1π' 8) ⊎ (x ≡ ST.∣ η₇ ∣₂)
      cases = two-cases first ST.∣ η₇ ∣₂ first-at-one

      -- The image of η₇ is nonzero since its η₉ product survives.
      mono : isInjective f
      mono x p = rec (λ r → r) (λ r → Empty.rec (necessary four (H.survives ST.∣ η² ∣₂
        (cong (fst A.E) (cong ST.∣_∣₂ (sym (∘∙-assoc q η₇ η₈)))
        ∙ cong ST.∣_∣₂ (suspend-composite-at 7 8 (q ∘∙ η₇) η₈)
        ∙ cong (fst by) (cong (fst f) (sym r) ∙ p) ∙ pres1 (snd by))))) (cases x)

    nine : BijectionIso (π'Gr 7 (S₊∙ 7)) (π'Gr 8 (S₊∙ 5))
    BijectionIso.fun nine = f
    BijectionIso.inj nine = mono
    BijectionIso.surj nine = Descend.descend 6 E₄ first-onto (H.M.zero boundary)

    ten : BijectionIso (π'Gr 8 (S₊∙ 7)) (π'Gr 9 (S₊∙ 5))
    BijectionIso.fun ten = g
    BijectionIso.inj ten = H.survives
    BijectionIso.surj ten = Descend.descend 7 A.E (onto-A four) killed

  nine-five : GroupEquiv (ℤGroup/ 2) (π'Gr 8 (S₊∙ 5))
  nine-five = compGroupEquiv first (BijectionIsoToGroupEquiv nine)

  ten-five : GroupEquiv (ℤGroup/ 2) (π'Gr 9 (S₊∙ 5))
  ten-five = compGroupEquiv second (BijectionIsoToGroupEquiv ten)
