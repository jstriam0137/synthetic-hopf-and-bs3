{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleDecomposition where

private
  module CircleDegree where
    -- A map from the twelve-sphere into the thirteen-skeleton cannot
    -- have nonzero degree on the twelve-cell. Its integral cohomology
    -- class is killed by six, while the degree group is torsion-free.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (equivToIso)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Int.Properties using (·Comm; ·suc→0)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (1π')
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; compGroupIso; invGroupIso)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
    open import StemSeven.ProjectiveExtension using (L)
    open import StemSeven.MooreJamesCell using (R)
    open import StemSeven.WordCoordinates using (D₁; D₅; encode; ninth; tenth)
    open import StemSeven.JamesPowers using (mul; W)
    open import NineJamesCoefficient using (D₆)
    open import NineJamesPowers using (sixth)
    open import CircleWordOrder using (module Step; twelve)
    import StemSeven.WordDerivative as D
    import StemSeven.ConeFactor as F
    import SevenReflection as S
    open import SevenIncidence using (Long)
    open PlusBis
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open IsGroupHom

    private
      pull : (n : Cubical.Data.Nat.ℕ) → GroupIso (coHomGr n W) (coHomGr n L)
      pull n = coHomIso n (equivToIso encode)
      shift = compGroupIso (invGroupIso (pull 11)) (compGroupIso (D.On.shift 9) (pull 9))
      abstract
        eleven : (x : coHom 11 L) → x ≡ 0ₕ 11
        eleven x = sym (Iso.ret (fst shift) x)
          ∙ cong (Iso.inv (fst shift)) (ninth _) ∙ pres1 (snd (invGroupIso shift))

        six : D₅ ⌣ D₁ ≡ mul 6 D₆
        six = gradedComm-⌣ 10 2 D₅ D₁
          ∙ cong (λ p → subst (λ n → coHom n L) p (D₁ ⌣ D₅))
            (isSetℕ _ _ (+'-comm 2 10) refl)
          ∙ transportRefl _ ∙ sixth (fst encode)

      module B = Step 10 4 D₅ D₆ eleven tenth twelve six
      module M = F.Read 11
      module Integer (G : Group₀) (e : GroupIso G ℤGroup) where
        z = GroupIso→GroupHom e
        abstract
          cancel : (x : fst G) → pos 6 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → x ≡ GroupStr.1g (snd G)
          cancel x p = sym (Iso.ret (fst e) x) ∙ cong (Iso.inv (fst e))
            (·suc→0 (fst z x) 5 (·Comm _ _ ∙ ℤ·≡· (pos 6) _
              ∙ sym (homPresℤ· z x (pos 6)) ∙ cong (fst z) p ∙ pres1 (snd z))
              ∙ sym (pres1 (snd z))) ∙ Iso.ret (fst e) _

      cancel = Integer.cancel M.G (πₙ'Sⁿ≅ℤ 11)

    module On (t : Long) where
      open S.On t using (to-R; X₁₃; covers)
      private
        d : Iso (R → coHomK 12) (X₁₃ → coHomK 12)
        d = elim.isIsoPrecompose to-R 14 (λ _ → coHomK 12 , Tr.isOfHLevelTrunc 14) covers

        abstract
          kill : (g : X₁₃ → coHomK 12) → pos 6 ℤ[ coHomGr 12 X₁₃ ]· ∣ g ∣₂ ≡ 0ₕ 12
          kill g = cong (pos 6 ℤ[ coHomGr 12 X₁₃ ]·_) (cong ∣_∣₂ (sym (Iso.sec d g)))
            ∙ sym (homPresℤ· (coHomMorph 12 to-R) ∣ Iso.inv d g ∣₂ (pos 6))
            ∙ cong (coHomFun 12 to-R) (B.annihilate ∣ Iso.inv d g ∣₂)

      abstract
        zero : (p : X₁₃ → S₊ 12) (f : S₊ 12 → X₁₃)
          (q : p (f (pt (S₊∙ 12))) ≡ pt (S₊∙ 12)) → ∣ (p ∘ f , q) ∣₂ ≡ 1π' 12
        zero p f q = cancel _ (M.reflect _ _
          (homPresℤ· M.read ∣ (p ∘ f , q) ∣₂ (pos 6)
            ∙ sym (homPresℤ· (coHomMorph 12 f) ∣ g ∣₂ (pos 6))
            ∙ cong (coHomFun 12 f) (kill g) ∙ sym (pres1 (snd M.read))))
          where
          g : X₁₃ → coHomK 12
          g x = Tr.∣ p x ∣

-- After killing the eleven-skeleton the readout splits over the
-- last two spheres. The correction on the twelve-cell extends one
-- cell farther, by the chosen extension of its collapse.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
import Cubical.Data.Unit
open import Cubical.Foundations.GroupoidLaws using (lCancel; rCancel; lUnit; assoc)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (scale; module Read)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.CellCollapse using (collapse)
open import SevenIncidence using (Long)
open import CellPowers using (Period; module Cell)
import CircleReach
import SevenReflection

module On (t : Long) where
  open Long t
  open SevenReflection.On t using (to-R; X₁₃; covers; project)
  X₁₂ = P.cofib a₁₁
  X₁₁ = P.cofib (Enhanced.a₁₀ e)
  private
    abstract
      covers₁₂ : isConnectedFun 13 (to-R ∘ P.inr)
      covers₁₂ = isConnectedComp to-R P.inr 13 (isConnectedFunSubtr 13 1 to-R covers)
        (inrConnected 13 (λ _ → Cubical.Data.Unit.tt) a₁₂ (isConnected→isConnectedFun 13 (sphereConnected 12)))

      disappears : (g : S₊ 12 → L) (y : S₊ 12 → X₁₂) →
        Sphere.value 11 (g ∘ collapse ∘ y) ≡ 1π' 13
      disappears g y = Tr.rec (ST.squash₂ _ _) (λ p →
        cong (Sphere.value 11) (funExt (λ x → cong g (sym (e₁₂ (y x)))))
        ∙ Read.Along.natural 11 (S₊∙ 12) g (h , p)
        ∙ cong (fst (Read.Along.read 11 (S₊∙ 12) g))
          (CircleDegree.On.zero t r₁₂ (P.inr ∘ y) p)
        ∙ IsGroupHom.pres1 (snd (Read.Along.read 11 (S₊∙ 12) g)))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 11 (sphereConnected 12)) (h (ptSn 12)) (ptSn 12)))
        where
        h : S₊ 12 → S₊ 12
        h = r₁₂ ∘ P.inr ∘ y

  module At (d : ℕ) (kill : Period d X₁₁) where
    u : X₁₃ → L
    u = power d ∘ project

    private
      abstract
        first : T.∥ Σ[ g ∈ (S₊ 12 → L) ] ((x : X₁₂) → u (P.inr x) ≡ g (collapse x)) ∥₁
        first = Cell.factor a₁₁ (u ∘ P.inr) (kill (λ z → project (P.inr (P.inr z))))

      module Next (g : S₊ 12 → L) (p : (x : X₁₂) → u (P.inr x) ≡ g (collapse x)) where
        v : X₁₃ → L
        v x = sym (g (r₁₂ x)) ∙ u x
        cancel : (x : X₁₂) → v (P.inr x) ≡ refl
        cancel x = cong₂ (λ s q → sym (g s) ∙ q) (e₁₂ x) (p x) ∙ lCancel _
        restore : (x : X₁₃) → g (r₁₂ x) ∙ v x ≡ u x
        restore x = assoc _ _ _ ∙ cong (_∙ u x) (rCancel _) ∙ sym (lUnit _)

    abstract
      thirteen : (x : fst (π'Gr 12 (S₊∙ 3))) → pos d ℤ[ π'Gr 12 (S₊∙ 3) ]· x ≡ 1π' 13
      thirteen x = T.rec2 (ST.squash₂ _ _) (λ { (g , p) (y , q) →
        cong (pos d ℤ[ π'Gr 12 (S₊∙ 3) ]·_) (sym q)
        ∙ sym (scale 11 d (project ∘ P.inr ∘ y))
        ∙ cong (Sphere.value 11) (funExt (p ∘ y)) ∙ disappears g y })
        first (CircleReach.From.reach 9 (to-R ∘ P.inr) covers₁₂ x)

      split : T.∥ Σ[ g ∈ (S₊ 12 → L) ] Σ[ h ∈ (S₊ 13 → L) ]
        ((x : X₁₃) → u x ≡ g (r₁₂ x) ∙ h (collapse x)) ∥₁
      split = T.rec T.squash₁ (λ { (g , p) → T.map
        (λ { (h , q) → g , h , λ x → sym (Next.restore g p x) ∙ cong (g (r₁₂ x) ∙_) (q x) })
        (Cell.factor a₁₂ (Next.v g p) T.∣ Next.cancel g p ∣₁) }) first
