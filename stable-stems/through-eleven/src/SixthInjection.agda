{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthInjection where

private
  module SixLetterColumn where
    -- The mixed class in degree 18 has coefficient three. This extends
    -- the comparison for S⁶ by one degree with three inverted.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Functions.Embedding using (isEmbedding)
    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (north; south; merid)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
    open import Cubical.ZCohomology.Base using (coHomK-ptd)
    open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
    open import DividedCoordinates using (cup)
    open import FiveColumns using (module Summands)
    open import SevenRestriction using (U; V; encode; u; module Extend; module Domain)
    import JamesWordClasses
    open JamesWordClasses.At 4 using (linear; quadratic; cubic)
    import SevenRestriction as R
    import SixLetterTest as Test
    import SixLetterProduct as Product
    import SixLetterExtension as M
    import TripleEM
    import SevenColumns
    import Cubical.Homotopy.EilenbergMacLane.GroupStructure
    open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
    open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
    import WordClasses
    import CoefficientShift as Shift
    import OddJames as O
    import SuspensionColumns as Columns

    module On (h : Ω (S₊∙ 7) →∙ Ω (S₊∙ 13))
      (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
      (A : AbGroup ℓ-zero) where
      private
        module N = R.On A
        module E = M.On A
        module Q = Summands V (S₊∙ 6) A 18
        module T = TripleEM.On A

        six : Coordinates 6 linear (EM∙ A 6)
        six = WordClasses.First.linear A 5 Test.connected linear (λ _ _ → refl)

        second : Coordinates 12 quadratic (EM∙ A 12)
        second = WordClasses.Step.raise A 5 4 linear quadratic (Shift.On.shift 6 4 A (cup 6 6))
          (Shift.On.shifts 6 4 A (cup 6 6)) (λ f w x → With.At.add A 11 f _ _) six

        abstract
          basis : Coordinates 18 (cubic ∘ fst encode) (EM∙ A 18)
          basis = transport-coordinates encode 18 cubic (EM∙ A 18)
            (WordClasses.Step.raise A 5 10 quadratic cubic (Shift.On.shift 6 10 A (cup 6 12))
              (Shift.On.shifts 6 10 A (cup 6 12)) (λ f w x → With.At.add A 17 f _ _) second)

        mixed : (coHomK-ptd 18 →∙ EM∙ A 18) ≃ S.∥ (V → S₊ 6 → EM A 18) ∥₂
        mixed = compEquiv (Shift.On.shift 6 10 A g , Shift.On.shifts 6 10 A g)
          (compEquiv (realize 12 u (S₊∙ 6 →∙ EM∙ A 18 ∙) ,
            subst (Coordinates 12 u) (sym (With.sphere A 6 12)) N.twelve)
            (S.map Q.forget , Q.mixed (N.away 1 5 5 refl)))
          where
          g = cup 6 12

        t : U → typ (coHomK-ptd 18)
        t = cubic ∘ fst encode
        times : S.∥ (U → EM A 18) ∥₂ → S.∥ (U → EM A 18) ∥₂
        times = S.map (λ (f : U → EM A 18) x → T.triple 18 (f x))
        product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (fst h w)) ∣₂
          ≡ S.∣ (λ w → t w +ₖ (t w +ₖ t w)) ∣₂
        product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
          ∙ cong (S.map (_∘ fst encode)) Product.mixed

        module C = Columns.For.On (S₊∙ 6) V
          (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) A
        module I = C.Initial 10 (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6))
          (isConnectedSubtr 12 1 (isConnectedPath 13 (sphereConnected 13) _ _))
        module D = Domain.On A

        off : (n : ℕ) → isContr (N.H (6 + n)) → isContr (N.H n)
          → isContr (D.H (6 + n)) → isEquiv (C.column (6 + n))
        off n a b = C.vanishing (6 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
          (sym (O.On.sphere A 6 n)) b)

        abstract
          first : C.Below 11
          first = I.through , off 5 (N.away 0 10 0 refl) (N.away 0 4 6 refl) (D.away 1 4 0 refl)

          square : (f : coHomK-ptd 18 →∙ EM∙ A 18) →
            C.column 18 (fst mixed f) ≡ times (realize 18 t (EM∙ A 18) f)
          square f = cong S.∣_∣₂ (E.Product.mixed f (fst h) u)
            ∙ cong (S.map (fst f ∘_)) product
            ∙ cong S.∣_∣₂ (funExt λ x → With.At.add A 17 f (t x) (t x +ₖ t x)
              ∙ cong (Cubical.Homotopy.EilenbergMacLane.GroupStructure._+ₖ_ {G = A} {n = 18} (fst f (t x)))
                (With.At.add A 17 f (t x) (t x)))

          eighteen : isEquiv (T.triple 0) → isEquiv (C.column 18)
          eighteen e = rCancelIsEquiv (C.column 18) (fst mixed)
            (subst isEquiv (sym (funExt square)) (snd (compEquiv (realize 18 t (EM∙ A 18) , basis)
              (times , T.on-classes 18 U e)))) (snd mixed)

      abstract
        embedding : isEquiv (T.triple 0) → isEmbedding (Extend.compare A 18 (fst h))
        embedding e = C.embedding 18 (((((((first , SevenColumns.On.twelve h p A) ,
          off 7 (N.away 1 0 10 refl) (N.away 0 6 4 refl) (D.away 2 0 4 refl)) ,
          off 8 (N.away 1 1 9 refl) (N.away 0 7 3 refl) (D.away 2 1 3 refl)) ,
          off 9 (N.away 1 2 8 refl) (N.away 0 8 2 refl) (D.away 2 2 2 refl)) ,
          off 10 (N.away 1 3 7 refl) (N.away 0 9 1 refl) (D.away 2 3 1 refl)) ,
          off 11 (N.away 1 4 6 refl) (N.away 0 10 0 refl) (D.away 2 4 0 refl)) , eighteen e)

private
  module TopDetection where
    -- Vanishing with all coefficients through n and with one specified
    -- coefficient group in degree n+1 kills maps out of π_{n+1}.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Data.Nat using (ℕ; suc; zero)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base
      using (πGr; π'Gr; π-comm; π'Gr≅πGr; GrIso-πΩ-π)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; AbGroup→Group)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom; invGroupIso)
    open import FibreCohomology using (Acyclic; loop-space; down)
    open import SixFibreDetection using (All)
    import FirstDetection

    private
      open IsGroupHom
      bottom : (n : ℕ) (X : Pointed₀) → All X (suc n) → All X 1
      bottom zero X a = a
      bottom (suc n) X a = bottom n X (λ A → down A (suc n) (a A))

      module Step (X : Pointed₀) (c : isConnected 3 (typ X)) where
        private
          shift = GrIso-πΩ-π {A = X} 0
          module G = GroupStr (snd (πGr 0 (Ω X)))
          ab : (x y : fst (πGr 0 (Ω X))) → x G.· y ≡ y G.· x
          ab x y = isoFunInjective (fst shift) _ _
            (pres· (snd shift) x y ∙ π-comm 0 {A = X} _ _ ∙ sym (pres· (snd shift) y x))

        connected : (n : ℕ) → All (Ω X) (suc n) → isConnected 3 (typ (Ω X))
        connected n a = FirstDetection.On.detect (Ω X) (isConnectedPath 2 c _ _)
          ab (bottom n (Ω X) a _)

    module With (A : AbGroup ℓ-zero) where
      private
        D = AbGroup→Group A
        module D = GroupStr (snd D)
        loops : (n : ℕ) (X : Pointed₀) → isConnected 3 (typ X) → All X n →
          Acyclic (typ X) A (suc n) → (f : GroupHom (πGr n X) D) →
          (x : fst (πGr n X)) → fst f x ≡ D.1g
        loops zero X c _ p f = FirstDetection.On.annihilate X (isConnectedSubtr 2 1 c) A p f
        loops (suc zero) X c _ p f x = cong (fst f) (sym (Iso.sec (fst t) x))
          ∙ FirstDetection.On.annihilate (Ω X) (isConnectedPath 2 c _ _) A (loop-space X c A 1 p)
            (compGroupHom (GroupIso→GroupHom t) f) (Iso.inv (fst t) x)
          where t = GrIso-πΩ-π {A = X} 0
        loops (suc (suc n)) X c b p f x = cong (fst f) (sym (Iso.sec (fst t) x))
          ∙ loops (suc n) (Ω X) (Step.connected X c n a) a (loop-space X c A (suc (suc n)) p)
            (compGroupHom (GroupIso→GroupHom t) f) (Iso.inv (fst t) x)
          where
          t = GrIso-πΩ-π {A = X} (suc n)
          a : All (Ω X) (suc n)
          a B = loop-space X c B (suc n) (b B)

      abstract
        annihilate : (n : ℕ) (X : Pointed₀) → isConnected 3 (typ X) → All X n →
          Acyclic (typ X) A (suc n) → (f : GroupHom (π'Gr n X) D) →
          (x : fst (π'Gr n X)) → fst f x ≡ D.1g
        annihilate n X c b p f x = cong (fst f) (sym (Iso.ret (fst (π'Gr≅πGr n X)) x))
          ∙ loops n X c b p (compGroupHom (GroupIso→GroupHom (invGroupIso (π'Gr≅πGr n X))) f)
            (Iso.fun (fst (π'Gr≅πGr n X)) x)

-- The exceptional triple cell has odd coefficient and cannot kill
-- a class of order two. No exponent bound on π₁₆(S⁶) is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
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
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.ZCohomology.Base using (coHomK)
open import StableStems.Vanishing using (fifth-stem)
open import FibreCohomology using (fibre; Acyclic)
open import SevenRestriction using (encode; u; letter; one)
open import SevenFibreHopf using (module Source)
import SevenRestriction as R
import SevenColumns
import SevenColumnsTest as Test
import InvertThree
import SevenFibre
import JamesWordClasses
import JamesCupLift
open IsGroupHom

private
  module W = JamesWordClasses.At 4
  module Cup = JamesCupLift.At 4
  X = S₊∙ 6
  B = π'Gr 15 X
  module L = InvertThree.At (Group→AbGroup B (π'-comm 14 {A = X}))

E₆ = suspMapπ'Hom {A = S₊∙ 6} 15

private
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

    abstract
      acyclic : Acyclic (typ G.fib) L.coefficients 16
      acyclic = fibre (fst D.j) (isConnectedSubtr 3 4 D.first) L.coefficients 16
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          L.coefficients 17 (SixLetterColumn.On.embedding h pulls L.coefficients L.invertible))) (pt F.fib)

      bottom : (x : fst B) → isInKer include x → isInKer L.unit x
      bottom x q = T.rec (Q _ _) (λ { (v , r) → cong (fst L.unit) (sym r)
        ∙ TopDetection.With.annihilate L.coefficients 15 G.fib (isConnectedSubtr 3 8 D.second)
            D.acyclic acyclic (compGroupHom (G.fib→A 15) L.unit) v })
        (G.Ker-A→B⊂Im-fib→A 15 x q)
        where
        Q : isSet (fst L.coefficients)
        Q = Cubical.Algebra.AbGroup.Base.AbGroupStr.is-set (snd L.coefficients)

      square : (x : fst B) → fst E₆ x ≡ Iso.fun adj (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = X} 15 u)
        ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      local : (x : fst B) → isInKer E₆ x → isInKer L.unit x
      local x q = bottom x (T.rec (S.squash₂ _ _) (λ { (y , r) → sym r
        ∙ cong (fst (F.B→fib 15)) (isContr→isProp vanishing y _) ∙ pres1 (snd (F.B→fib 15)) })
        (F.Ker-fib→A⊂Im-B→fib 15 (fst include x)
          (sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x) ∙ q) ∙ pres1 (snd (Source.down 15)))))

abstract
  injective : (x : fst B) → pos 2 ℤ[ B ]· x ≡ 1π' 16 → isInKer E₆ x → x ≡ 1π' 16
  injective x two q = T.rec (S.squash₂ _ _)
    (λ { (h , p) → L.detect x two (On.local h p x q) }) (Cup.extension encode one u letter)
