{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthExponent where

-- The integral James comparison with arbitrary coefficients shows
-- that 3 annihilates the kernel of π₁₆(S⁶) → π₁₇(S⁷).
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
open IsGroupHom

private
  module W = JamesWordClasses.At 4
  module Cup = JamesCupLift.At 4
  X = S₊∙ 6
  B = π'Gr 15 X
  A = Group→AbGroup B (π'-comm 14 {A = X})
  module R' = TorsionRestriction.On A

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
      bound : R'.At.Bound 16 G.fib
      bound = R'.At.fibre 16 (fst D.j) (isConnectedSubtr 3 4 D.first)
        (R.restriction (fst h) refl (fst D.j) (λ _ → refl) A 16
          (SevenColumns.On.embedding h pulls A))
        (SixLetterObstruction.On.restriction h pulls A (fst D.j) (λ _ → refl))
        (pt F.fib) (pt G.fib)

      bottom : (x : fst B) → isInKer include x → pos 3 ℤ[ B ]· x ≡ 1π' 16
      bottom x q = T.rec (S.squash₂ _ _) (λ { (v , r) → cong (pos 3 ℤ[ B ]·_) (sym r)
        ∙ TorsionDetection.With.annihilate A 15 G.fib (isConnectedSubtr 3 8 D.second)
            D.acyclic bound (G.fib→A 15) v })
        (G.Ker-A→B⊂Im-fib→A 15 x q)

      square : (x : fst B) → fst E₆ x ≡ Iso.fun adj (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = X} 15 u)
        ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      local : (x : fst B) → isInKer E₆ x → pos 3 ℤ[ B ]· x ≡ 1π' 16
      local x q = bottom x (T.rec (S.squash₂ _ _) (λ { (y , r) → sym r
        ∙ cong (fst (F.B→fib 15)) (isContr→isProp vanishing y _) ∙ pres1 (snd (F.B→fib 15)) })
        (F.Ker-fib→A⊂Im-B→fib 15 (fst include x)
          (sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x) ∙ q) ∙ pres1 (snd (Source.down 15)))))

abstract
  annihilate : (x : fst B) → isInKer E₆ x → pos 3 ℤ[ B ]· x ≡ 1π' 16
  annihilate x q = T.rec (S.squash₂ _ _)
    (λ { (h , p) → On.local h p x q }) (Cup.extension encode one u letter)
