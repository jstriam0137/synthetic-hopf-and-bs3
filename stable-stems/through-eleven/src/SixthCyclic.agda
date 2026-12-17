{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthCyclic where

-- The James fibre contributes at most one generator of order dividing
-- three. In particular any nonzero kernel class spans the kernel.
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
open IsGroupHom

private
  module W = JamesWordClasses.At 4
  module Cup = JamesCupLift.At 4
  X = S₊∙ 6
  B = π'Gr 15 X

E₆ = suspMapπ'Hom {A = S₊∙ 6} 15

Presentation : Type₀
Presentation = Σ[ a ∈ GroupHom (ℤGroup/ 3) B ]
  (((x : fst (ℤGroup/ 3)) → isInKer E₆ (fst a x)) ×
   ((x : fst B) → isInKer E₆ x → isInIm a x))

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

      square : (x : fst B) → fst E₆ x ≡ Iso.fun adj (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = X} 15 u)
        ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      local : (x : fst B) → isInKer E₆ x → isInIm (G.fib→A 15) x
      local x q = G.Ker-A→B⊂Im-fib→A 15 x (T.rec (S.squash₂ _ _) (λ { (y , r) → sym r
        ∙ cong (fst (F.B→fib 15)) (isContr→isProp vanishing y _) ∙ pres1 (snd (F.B→fib 15)) })
        (F.Ker-fib→A⊂Im-B→fib 15 (fst include x)
          (sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x) ∙ q) ∙ pres1 (snd (Source.down 15)))))

      killed : (x : fst H) → isInKer E₆ (fst (G.fib→A 15) x)
      killed x = square _ ∙ cong (Iso.fun adj)
        (cong (fst project) (G.Im-fib→A⊂Ker-A→B 15 _ T.∣ x , refl ∣₁) ∙ pres1 (snd project))
        ∙ pres1 (snd (Source.adj 15))

      realize : (a : fst H) → isSurjective (L.powers a) → Presentation
      realize a surj = compGroupHom (L.powers a) (G.fib→A 15) ,
        (λ i → killed (fst (L.powers a) i)) , λ x w → T.rec T.squash₁
          (λ { (u , r) → T.map (λ { (i , t) → i , cong (fst (G.fib→A 15)) t ∙ r }) (surj u) })
          (local x w)

abstract
  cyclic : T.∥ Presentation ∥₁
  cyclic = T.rec T.squash₁ (λ { (h , p) → T.map (λ { (a , s) → On.realize h p a s })
    (On.generates h p) }) (Cup.extension encode one u letter)

  bound : Bound 3 (Ker E₆)
  bound = T.rec (isPropBound _ _) (λ { (f , e , a) →
    finite-cover-bound (λ x → fst f x , e x) (λ { (y , p) →
      T.map (λ { (i , r) → i , Σ≡Prop (isPropIsInKer E₆) r }) (a y p) }) }) cyclic
