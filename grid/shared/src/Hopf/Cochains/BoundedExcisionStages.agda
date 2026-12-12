{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.BoundedExcisionStages where

-- Bounded-rank concrete excision for the named-record cochains.  The
-- certificate cover is derived from ordinary downward-closed regions.
-- The specified commuting path survives every field and every rank.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (isContrUnit*)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (Dec)
import Hopf.Cochains.BoundedCochains as Records
import Hopf.Cochains.BoundedViews as Views
import Hopf.Cochains.CertificateCover as Certificates
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.CochainExcision

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ)
  where

  module C = Records.Construction Cell proper inclusive weaken rank
  open C
  private module V = Views.Construction Cell proper inclusive weaken rank
  module Cert = Certificates.Construction Cell inclusive reflexive

  module Cover
    (U L R O : Region)
    (propU : (p : Cell) → isProp (U p))
    (propL : (p : Cell) → isProp (L p))
    (propR : (p : Cell) → isProp (R p))
    (propO : (p : Cell) → isProp (O p))
    (downL : Cert.DownwardClosed L) (downR : Cert.DownwardClosed R)
    (lu : (p : Cell) → L p → U p)
    (ru : (p : Cell) → R p → U p)
    (ol : (p : Cell) → O p → L p)
    (or : (p : Cell) → O p → R p)
    (both : (p : Cell) → L p → R p → O p)
    (neither : (p : Cell) → (L p → ⊥) → (R p → ⊥) → U p → ⊥)
    (dl : (p : Cell) → Dec (L p)) (dr : (p : Cell) → Dec (R p))
    where

    module CC = Cert.Cover U L R O propU propL propR propO
      downL downR lu ru ol or both neither dl dr

    compositePath : I → (p : Cell) → O p → U p
    compositePath i p o = propU p (lu p (ol p o)) (ru p (or p o)) i

    module Target (X : Type ℓ) where

      cochainSquare0 : (s : Cochain0 U X)
        → res0 ol {X = X} (res0 lu {X = X} s)
          ≡ res0 or {X = X} (res0 ru {X = X} s)
      cochainSquare0 s i = res0 (compositePath i) {X = X} s

      abstract
        cochainPullback0 :
          IsPullback {lb = res0 ol {X = X}} {rb = res0 or {X = X}}
            (res0 lu {X = X}) (res0 ru {X = X}) cochainSquare0
        cochainPullback0 =
          pullbackAlongEquivalences
            {lb = res0 ol {X = X}} {rb = res0 or {X = X}}
            (res0 lu {X = X}) (res0 ru {X = X}) cochainSquare0
            (isEquivFromIsContr (res0 lu {X = X}) isContrUnit* isContrUnit*)
            (isEquivFromIsContr (res0 or {X = X}) isContrUnit* isContrUnit*)

      -- Excision for one attachment. The lower cochain gives the boundary
      -- of each new cell. Its possible extensions glue over the certificate
      -- cover. The pullback for the total cochain then follows fibrewise.
      module Layer (n : ℕ) (Previous : Region → Type ℓ → Type ℓ)
        (restrict : {A B : Region} → ((p : Cell) → A p → B p)
          → {Y : Type ℓ} → Previous B Y → Previous A Y)
        (constant : (A : Region) {Y : Type ℓ} → Y → Previous A Y) where

        Fields : (V : Region) → Previous V X → Type ℓ
        Fields V s = (p : Cell) → rank p ≡ n → (u : Certificate V p)
          → Σ X (λ x → restrict (includeFaces u) {Y = X} s ≡ constant (Below p) x)

        module Glue (s : Previous U X) = FieldExcision
          Cell (λ p → rank p ≡ n)
          (Certificate U) (Certificate L) (Certificate R) (Certificate O)
          CC.unionCertificateProp CC.leftCertificateProp
          CC.rightCertificateProp CC.overlapCertificateProp
          CC.leftInclusion CC.rightInclusion CC.overlapLeft CC.overlapRight
          CC.bothCertificates CC.neitherCertificate CC.leftDecision CC.rightDecision
          (λ p _ u → Σ X (λ x →
            restrict (includeFaces u) {Y = X} s ≡ constant (Below p) x))
          CC.certificateCommute

        module Extend
          (base : (s : Previous U X)
            → restrict ol (restrict lu s) ≡ restrict or (restrict ru s))
          (previous-pullback :
            IsPullback {lb = restrict ol} {rb = restrict or}
              (restrict lu) (restrict ru) base)
          (mapField : {V W : Region} (j : (p : Cell) → V p → W p)
            (s : Previous W X) → Fields W s → Fields V (restrict j s))
          (square : (s : Previous U X) (t : Fields U s) →
            PathP (λ i → Fields O (base s i))
              (mapField ol (restrict lu s) (mapField lu s t))
              (mapField or (restrict ru s) (mapField ru s t))) where

          left = mapField lu
          right = mapField ru
          bottomLeft = mapField ol
          bottomRight = mapField or
          fieldSquare = square
          module Total = TotalSquare (restrict lu) (restrict ru) (restrict ol) (restrict or)
            base (Fields U) (Fields L) (Fields R) (Fields O) left right bottomLeft bottomRight square

          module Glued (fibres : (s : Previous U X) → isEquiv (Total.fiberMatch s)) where
            total : Σ (Previous U X) (Fields U)
              ≃ Pullback Total.totalBottomLeft Total.totalBottomRight
            total = pullbackMap {lb = Total.totalBottomLeft} {rb = Total.totalBottomRight}
              Total.totalLeft Total.totalRight Total.totalSquare ,
              Total.sectionTotalPullback previous-pullback fibres

      private module At0 = Layer 0 Cochain0 res0 const0 using (Fields; module Glue)
      open At0 public using () renaming (Fields to Fields0; module Glue to FieldsGlue0)

      private
        module Step1 = Layer.Extend 0 Cochain0 res0 const0 cochainSquare0 cochainPullback0
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step1 public using () renaming
        (left to fieldLeft0; right to fieldRight0
        ; bottomLeft to fieldBottomLeft0; bottomRight to fieldBottomRight0
        ; fieldSquare to fieldSquare0; module Total to Total0)

      abstract
        fiberEquiv0 : (s : Cochain0 U X) → isEquiv (Total0.fiberMatch s)
        fiberEquiv0 = FieldsGlue0.fieldsPathPGluing
      totalEquiv0 = Step1.Glued.total fiberEquiv0
      cochainView1 = V.cochainViewIso1 {X = X}

      unpackPullback1 : Iso (Pullback (res1 ol {X = X}) (res1 or {X = X}))
        (Pullback Total0.totalBottomLeft Total0.totalBottomRight)
      Iso.fun unpackPullback1 (l , r , p) =
        Iso.fun (cochainView1 L) l , Iso.fun (cochainView1 R) r , cong (Iso.fun (cochainView1 O)) p
      Iso.inv unpackPullback1 (l , r , p) =
        Iso.inv (cochainView1 L) l , Iso.inv (cochainView1 R) r , cong (Iso.inv (cochainView1 O)) p
      Iso.sec unpackPullback1 _ = refl
      Iso.ret unpackPullback1 _ = refl

      cochainSquare1 : (s : Cochain1 U X)
        → res1 ol {X = X} (res1 lu {X = X} s) ≡ res1 or {X = X} (res1 ru {X = X} s)
      cochainSquare1 s i = res1 (compositePath i) {X = X} s

      abstract
        cochainPullback1 : IsPullback {lb = res1 ol {X = X}} {rb = res1 or {X = X}}
          (res1 lu {X = X}) (res1 ru {X = X}) cochainSquare1
        cochainPullback1 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res1 ol {X = X}} {rb = res1 or {X = X}}
            (res1 lu {X = X}) (res1 ru {X = X}) cochainSquare1)
          (isoToEquiv unpackPullback1) (snd (compEquiv (isoToEquiv (cochainView1 U)) totalEquiv0))

      private module At1 = Layer 1 Cochain1 res1 const1 using (Fields; module Glue)
      open At1 public using () renaming (Fields to Fields1; module Glue to FieldsGlue1)

      private
        module Step2 = Layer.Extend 1 Cochain1 res1 const1 cochainSquare1 cochainPullback1
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step2 public using () renaming
        (left to fieldLeft1; right to fieldRight1
        ; bottomLeft to fieldBottomLeft1; bottomRight to fieldBottomRight1
        ; fieldSquare to fieldSquare1; module Total to Total1)

      abstract
        fiberEquiv1 : (s : Cochain1 U X) → isEquiv (Total1.fiberMatch s)
        fiberEquiv1 = FieldsGlue1.fieldsPathPGluing
      totalEquiv1 = Step2.Glued.total fiberEquiv1
      cochainView2 = V.cochainViewIso2 {X = X}

      unpackPullback2 : Iso (Pullback (res2 ol {X = X}) (res2 or {X = X}))
        (Pullback Total1.totalBottomLeft Total1.totalBottomRight)
      Iso.fun unpackPullback2 (l , r , p) =
        Iso.fun (cochainView2 L) l , Iso.fun (cochainView2 R) r , cong (Iso.fun (cochainView2 O)) p
      Iso.inv unpackPullback2 (l , r , p) =
        Iso.inv (cochainView2 L) l , Iso.inv (cochainView2 R) r , cong (Iso.inv (cochainView2 O)) p
      Iso.sec unpackPullback2 _ = refl
      Iso.ret unpackPullback2 _ = refl

      cochainSquare2 : (s : Cochain2 U X)
        → res2 ol {X = X} (res2 lu {X = X} s) ≡ res2 or {X = X} (res2 ru {X = X} s)
      cochainSquare2 s i = res2 (compositePath i) {X = X} s

      abstract
        cochainPullback2 : IsPullback {lb = res2 ol {X = X}} {rb = res2 or {X = X}}
          (res2 lu {X = X}) (res2 ru {X = X}) cochainSquare2
        cochainPullback2 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res2 ol {X = X}} {rb = res2 or {X = X}}
            (res2 lu {X = X}) (res2 ru {X = X}) cochainSquare2)
          (isoToEquiv unpackPullback2) (snd (compEquiv (isoToEquiv (cochainView2 U)) totalEquiv1))

      private module At2 = Layer 2 Cochain2 res2 const2 using (Fields; module Glue)
      open At2 public using () renaming (Fields to Fields2; module Glue to FieldsGlue2)

      private
        module Step3 = Layer.Extend 2 Cochain2 res2 const2 cochainSquare2 cochainPullback2
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step3 public using () renaming
        (left to fieldLeft2; right to fieldRight2
        ; bottomLeft to fieldBottomLeft2; bottomRight to fieldBottomRight2
        ; fieldSquare to fieldSquare2; module Total to Total2)

      abstract
        fiberEquiv2 : (s : Cochain2 U X) → isEquiv (Total2.fiberMatch s)
        fiberEquiv2 = FieldsGlue2.fieldsPathPGluing
      totalEquiv2 = Step3.Glued.total fiberEquiv2
      cochainView3 = V.cochainViewIso3 {X = X}

      unpackPullback3 : Iso (Pullback (res3 ol {X = X}) (res3 or {X = X}))
        (Pullback Total2.totalBottomLeft Total2.totalBottomRight)
      Iso.fun unpackPullback3 (l , r , p) =
        Iso.fun (cochainView3 L) l , Iso.fun (cochainView3 R) r , cong (Iso.fun (cochainView3 O)) p
      Iso.inv unpackPullback3 (l , r , p) =
        Iso.inv (cochainView3 L) l , Iso.inv (cochainView3 R) r , cong (Iso.inv (cochainView3 O)) p
      Iso.sec unpackPullback3 _ = refl
      Iso.ret unpackPullback3 _ = refl

      cochainSquare3 : (s : Cochain3 U X)
        → res3 ol {X = X} (res3 lu {X = X} s) ≡ res3 or {X = X} (res3 ru {X = X} s)
      cochainSquare3 s i = res3 (compositePath i) {X = X} s

      abstract
        cochainPullback3 : IsPullback {lb = res3 ol {X = X}} {rb = res3 or {X = X}}
          (res3 lu {X = X}) (res3 ru {X = X}) cochainSquare3
        cochainPullback3 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res3 ol {X = X}} {rb = res3 or {X = X}}
            (res3 lu {X = X}) (res3 ru {X = X}) cochainSquare3)
          (isoToEquiv unpackPullback3) (snd (compEquiv (isoToEquiv (cochainView3 U)) totalEquiv2))

      private module At3 = Layer 3 Cochain3 res3 const3 using (Fields; module Glue)
      open At3 public using () renaming (Fields to Fields3; module Glue to FieldsGlue3)

      private
        module Step4 = Layer.Extend 3 Cochain3 res3 const3 cochainSquare3 cochainPullback3
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step4 public using () renaming
        (left to fieldLeft3; right to fieldRight3
        ; bottomLeft to fieldBottomLeft3; bottomRight to fieldBottomRight3
        ; fieldSquare to fieldSquare3; module Total to Total3)

      abstract
        fiberEquiv3 : (s : Cochain3 U X) → isEquiv (Total3.fiberMatch s)
        fiberEquiv3 = FieldsGlue3.fieldsPathPGluing
      totalEquiv3 = Step4.Glued.total fiberEquiv3
      cochainView4 = V.cochainViewIso4 {X = X}

      unpackPullback4 : Iso (Pullback (res4 ol {X = X}) (res4 or {X = X}))
        (Pullback Total3.totalBottomLeft Total3.totalBottomRight)
      Iso.fun unpackPullback4 (l , r , p) =
        Iso.fun (cochainView4 L) l , Iso.fun (cochainView4 R) r , cong (Iso.fun (cochainView4 O)) p
      Iso.inv unpackPullback4 (l , r , p) =
        Iso.inv (cochainView4 L) l , Iso.inv (cochainView4 R) r , cong (Iso.inv (cochainView4 O)) p
      Iso.sec unpackPullback4 _ = refl
      Iso.ret unpackPullback4 _ = refl

      cochainSquare4 : (s : Cochain4 U X)
        → res4 ol {X = X} (res4 lu {X = X} s) ≡ res4 or {X = X} (res4 ru {X = X} s)
      cochainSquare4 s i = res4 (compositePath i) {X = X} s

      abstract
        cochainPullback4 : IsPullback {lb = res4 ol {X = X}} {rb = res4 or {X = X}}
          (res4 lu {X = X}) (res4 ru {X = X}) cochainSquare4
        cochainPullback4 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res4 ol {X = X}} {rb = res4 or {X = X}}
            (res4 lu {X = X}) (res4 ru {X = X}) cochainSquare4)
          (isoToEquiv unpackPullback4) (snd (compEquiv (isoToEquiv (cochainView4 U)) totalEquiv3))

      private module At4 = Layer 4 Cochain4 res4 const4 using (Fields; module Glue)
      open At4 public using () renaming (Fields to Fields4; module Glue to FieldsGlue4)

      private
        module Step5 = Layer.Extend 4 Cochain4 res4 const4 cochainSquare4 cochainPullback4
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step5 public using () renaming
        (left to fieldLeft4; right to fieldRight4
        ; bottomLeft to fieldBottomLeft4; bottomRight to fieldBottomRight4
        ; fieldSquare to fieldSquare4; module Total to Total4)

      abstract
        fiberEquiv4 : (s : Cochain4 U X) → isEquiv (Total4.fiberMatch s)
        fiberEquiv4 = FieldsGlue4.fieldsPathPGluing
      totalEquiv4 = Step5.Glued.total fiberEquiv4
      cochainView5 = V.cochainViewIso5 {X = X}

      unpackPullback5 : Iso (Pullback (res5 ol {X = X}) (res5 or {X = X}))
        (Pullback Total4.totalBottomLeft Total4.totalBottomRight)
      Iso.fun unpackPullback5 (l , r , p) =
        Iso.fun (cochainView5 L) l , Iso.fun (cochainView5 R) r , cong (Iso.fun (cochainView5 O)) p
      Iso.inv unpackPullback5 (l , r , p) =
        Iso.inv (cochainView5 L) l , Iso.inv (cochainView5 R) r , cong (Iso.inv (cochainView5 O)) p
      Iso.sec unpackPullback5 _ = refl
      Iso.ret unpackPullback5 _ = refl

      cochainSquare5 : (s : Cochain5 U X)
        → res5 ol {X = X} (res5 lu {X = X} s) ≡ res5 or {X = X} (res5 ru {X = X} s)
      cochainSquare5 s i = res5 (compositePath i) {X = X} s

      abstract
        cochainPullback5 : IsPullback {lb = res5 ol {X = X}} {rb = res5 or {X = X}}
          (res5 lu {X = X}) (res5 ru {X = X}) cochainSquare5
        cochainPullback5 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res5 ol {X = X}} {rb = res5 or {X = X}}
            (res5 lu {X = X}) (res5 ru {X = X}) cochainSquare5)
          (isoToEquiv unpackPullback5) (snd (compEquiv (isoToEquiv (cochainView5 U)) totalEquiv4))

      private module At5 = Layer 5 Cochain5 res5 const5 using (Fields; module Glue)
      open At5 public using () renaming (Fields to Fields5; module Glue to FieldsGlue5)

      private
        module Step6 = Layer.Extend 5 Cochain5 res5 const5 cochainSquare5 cochainPullback5
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step6 public using () renaming
        (left to fieldLeft5; right to fieldRight5
        ; bottomLeft to fieldBottomLeft5; bottomRight to fieldBottomRight5
        ; fieldSquare to fieldSquare5; module Total to Total5)

      abstract
        fiberEquiv5 : (s : Cochain5 U X) → isEquiv (Total5.fiberMatch s)
        fiberEquiv5 = FieldsGlue5.fieldsPathPGluing
      totalEquiv5 = Step6.Glued.total fiberEquiv5
      cochainView6 = V.cochainViewIso6 {X = X}

      unpackPullback6 : Iso (Pullback (res6 ol {X = X}) (res6 or {X = X}))
        (Pullback Total5.totalBottomLeft Total5.totalBottomRight)
      Iso.fun unpackPullback6 (l , r , p) =
        Iso.fun (cochainView6 L) l , Iso.fun (cochainView6 R) r , cong (Iso.fun (cochainView6 O)) p
      Iso.inv unpackPullback6 (l , r , p) =
        Iso.inv (cochainView6 L) l , Iso.inv (cochainView6 R) r , cong (Iso.inv (cochainView6 O)) p
      Iso.sec unpackPullback6 _ = refl
      Iso.ret unpackPullback6 _ = refl

      cochainSquare6 : (s : Cochain6 U X)
        → res6 ol {X = X} (res6 lu {X = X} s) ≡ res6 or {X = X} (res6 ru {X = X} s)
      cochainSquare6 s i = res6 (compositePath i) {X = X} s

      abstract
        cochainPullback6 : IsPullback {lb = res6 ol {X = X}} {rb = res6 or {X = X}}
          (res6 lu {X = X}) (res6 ru {X = X}) cochainSquare6
        cochainPullback6 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res6 ol {X = X}} {rb = res6 or {X = X}}
            (res6 lu {X = X}) (res6 ru {X = X}) cochainSquare6)
          (isoToEquiv unpackPullback6) (snd (compEquiv (isoToEquiv (cochainView6 U)) totalEquiv5))

      private module At6 = Layer 6 Cochain6 res6 const6 using (Fields; module Glue)
      open At6 public using () renaming (Fields to Fields6; module Glue to FieldsGlue6)

      private
        module Step7 = Layer.Extend 6 Cochain6 res6 const6 cochainSquare6 cochainPullback6
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step7 public using () renaming
        (left to fieldLeft6; right to fieldRight6
        ; bottomLeft to fieldBottomLeft6; bottomRight to fieldBottomRight6
        ; fieldSquare to fieldSquare6; module Total to Total6)

      abstract
        fiberEquiv6 : (s : Cochain6 U X) → isEquiv (Total6.fiberMatch s)
        fiberEquiv6 = FieldsGlue6.fieldsPathPGluing
      totalEquiv6 = Step7.Glued.total fiberEquiv6
      cochainView7 = V.cochainViewIso7 {X = X}

      unpackPullback7 : Iso (Pullback (res7 ol {X = X}) (res7 or {X = X}))
        (Pullback Total6.totalBottomLeft Total6.totalBottomRight)
      Iso.fun unpackPullback7 (l , r , p) =
        Iso.fun (cochainView7 L) l , Iso.fun (cochainView7 R) r , cong (Iso.fun (cochainView7 O)) p
      Iso.inv unpackPullback7 (l , r , p) =
        Iso.inv (cochainView7 L) l , Iso.inv (cochainView7 R) r , cong (Iso.inv (cochainView7 O)) p
      Iso.sec unpackPullback7 _ = refl
      Iso.ret unpackPullback7 _ = refl

      cochainSquare7 : (s : Cochain7 U X)
        → res7 ol {X = X} (res7 lu {X = X} s) ≡ res7 or {X = X} (res7 ru {X = X} s)
      cochainSquare7 s i = res7 (compositePath i) {X = X} s

      abstract
        cochainPullback7 : IsPullback {lb = res7 ol {X = X}} {rb = res7 or {X = X}}
          (res7 lu {X = X}) (res7 ru {X = X}) cochainSquare7
        cochainPullback7 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res7 ol {X = X}} {rb = res7 or {X = X}}
            (res7 lu {X = X}) (res7 ru {X = X}) cochainSquare7)
          (isoToEquiv unpackPullback7) (snd (compEquiv (isoToEquiv (cochainView7 U)) totalEquiv6))

      private module At7 = Layer 7 Cochain7 res7 const7 using (Fields; module Glue)
      open At7 public using () renaming (Fields to Fields7; module Glue to FieldsGlue7)

      private
        module Step8 = Layer.Extend 7 Cochain7 res7 const7 cochainSquare7 cochainPullback7
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step8 public using () renaming
        (left to fieldLeft7; right to fieldRight7
        ; bottomLeft to fieldBottomLeft7; bottomRight to fieldBottomRight7
        ; fieldSquare to fieldSquare7; module Total to Total7)

      abstract
        fiberEquiv7 : (s : Cochain7 U X) → isEquiv (Total7.fiberMatch s)
        fiberEquiv7 = FieldsGlue7.fieldsPathPGluing
      totalEquiv7 = Step8.Glued.total fiberEquiv7
      cochainView8 = V.cochainViewIso8 {X = X}

      unpackPullback8 : Iso (Pullback (res8 ol {X = X}) (res8 or {X = X}))
        (Pullback Total7.totalBottomLeft Total7.totalBottomRight)
      Iso.fun unpackPullback8 (l , r , p) =
        Iso.fun (cochainView8 L) l , Iso.fun (cochainView8 R) r , cong (Iso.fun (cochainView8 O)) p
      Iso.inv unpackPullback8 (l , r , p) =
        Iso.inv (cochainView8 L) l , Iso.inv (cochainView8 R) r , cong (Iso.inv (cochainView8 O)) p
      Iso.sec unpackPullback8 _ = refl
      Iso.ret unpackPullback8 _ = refl

      cochainSquare8 : (s : Cochain8 U X)
        → res8 ol {X = X} (res8 lu {X = X} s) ≡ res8 or {X = X} (res8 ru {X = X} s)
      cochainSquare8 s i = res8 (compositePath i) {X = X} s

      abstract
        cochainPullback8 : IsPullback {lb = res8 ol {X = X}} {rb = res8 or {X = X}}
          (res8 lu {X = X}) (res8 ru {X = X}) cochainSquare8
        cochainPullback8 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res8 ol {X = X}} {rb = res8 or {X = X}}
            (res8 lu {X = X}) (res8 ru {X = X}) cochainSquare8)
          (isoToEquiv unpackPullback8) (snd (compEquiv (isoToEquiv (cochainView8 U)) totalEquiv7))

      private module At8 = Layer 8 Cochain8 res8 const8 using (Fields; module Glue)
      open At8 public using () renaming (Fields to Fields8; module Glue to FieldsGlue8)

      private
        module Step9 = Layer.Extend 8 Cochain8 res8 const8 cochainSquare8 cochainPullback8
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step9 public using () renaming
        (left to fieldLeft8; right to fieldRight8
        ; bottomLeft to fieldBottomLeft8; bottomRight to fieldBottomRight8
        ; fieldSquare to fieldSquare8; module Total to Total8)

      abstract
        fiberEquiv8 : (s : Cochain8 U X) → isEquiv (Total8.fiberMatch s)
        fiberEquiv8 = FieldsGlue8.fieldsPathPGluing
      totalEquiv8 = Step9.Glued.total fiberEquiv8
      cochainView9 = V.cochainViewIso9 {X = X}

      unpackPullback9 : Iso (Pullback (res9 ol {X = X}) (res9 or {X = X}))
        (Pullback Total8.totalBottomLeft Total8.totalBottomRight)
      Iso.fun unpackPullback9 (l , r , p) =
        Iso.fun (cochainView9 L) l , Iso.fun (cochainView9 R) r , cong (Iso.fun (cochainView9 O)) p
      Iso.inv unpackPullback9 (l , r , p) =
        Iso.inv (cochainView9 L) l , Iso.inv (cochainView9 R) r , cong (Iso.inv (cochainView9 O)) p
      Iso.sec unpackPullback9 _ = refl
      Iso.ret unpackPullback9 _ = refl

      cochainSquare9 : (s : Cochain9 U X)
        → res9 ol {X = X} (res9 lu {X = X} s) ≡ res9 or {X = X} (res9 ru {X = X} s)
      cochainSquare9 s i = res9 (compositePath i) {X = X} s

      abstract
        cochainPullback9 : IsPullback {lb = res9 ol {X = X}} {rb = res9 or {X = X}}
          (res9 lu {X = X}) (res9 ru {X = X}) cochainSquare9
        cochainPullback9 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res9 ol {X = X}} {rb = res9 or {X = X}}
            (res9 lu {X = X}) (res9 ru {X = X}) cochainSquare9)
          (isoToEquiv unpackPullback9) (snd (compEquiv (isoToEquiv (cochainView9 U)) totalEquiv8))

      private module At9 = Layer 9 Cochain9 res9 const9 using (Fields; module Glue)
      open At9 public using () renaming (Fields to Fields9; module Glue to FieldsGlue9)

      private
        module Step10 = Layer.Extend 9 Cochain9 res9 const9 cochainSquare9 cochainPullback9
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step10 public using () renaming
        (left to fieldLeft9; right to fieldRight9
        ; bottomLeft to fieldBottomLeft9; bottomRight to fieldBottomRight9
        ; fieldSquare to fieldSquare9; module Total to Total9)

      abstract
        fiberEquiv9 : (s : Cochain9 U X) → isEquiv (Total9.fiberMatch s)
        fiberEquiv9 = FieldsGlue9.fieldsPathPGluing
      totalEquiv9 = Step10.Glued.total fiberEquiv9
      cochainView10 = V.cochainViewIso10 {X = X}

      unpackPullback10 : Iso (Pullback (res10 ol {X = X}) (res10 or {X = X}))
        (Pullback Total9.totalBottomLeft Total9.totalBottomRight)
      Iso.fun unpackPullback10 (l , r , p) =
        Iso.fun (cochainView10 L) l , Iso.fun (cochainView10 R) r , cong (Iso.fun (cochainView10 O)) p
      Iso.inv unpackPullback10 (l , r , p) =
        Iso.inv (cochainView10 L) l , Iso.inv (cochainView10 R) r , cong (Iso.inv (cochainView10 O)) p
      Iso.sec unpackPullback10 _ = refl
      Iso.ret unpackPullback10 _ = refl

      cochainSquare10 : (s : Cochain10 U X)
        → res10 ol {X = X} (res10 lu {X = X} s) ≡ res10 or {X = X} (res10 ru {X = X} s)
      cochainSquare10 s i = res10 (compositePath i) {X = X} s

      abstract
        cochainPullback10 : IsPullback {lb = res10 ol {X = X}} {rb = res10 or {X = X}}
          (res10 lu {X = X}) (res10 ru {X = X}) cochainSquare10
        cochainPullback10 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res10 ol {X = X}} {rb = res10 or {X = X}}
            (res10 lu {X = X}) (res10 ru {X = X}) cochainSquare10)
          (isoToEquiv unpackPullback10) (snd (compEquiv (isoToEquiv (cochainView10 U)) totalEquiv9))

      private module At10 = Layer 10 Cochain10 res10 const10 using (Fields; module Glue)
      open At10 public using () renaming (Fields to Fields10; module Glue to FieldsGlue10)

      private
        module Step11 = Layer.Extend 10 Cochain10 res10 const10 cochainSquare10 cochainPullback10
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step11 public using () renaming
        (left to fieldLeft10; right to fieldRight10
        ; bottomLeft to fieldBottomLeft10; bottomRight to fieldBottomRight10
        ; fieldSquare to fieldSquare10; module Total to Total10)

      abstract
        fiberEquiv10 : (s : Cochain10 U X) → isEquiv (Total10.fiberMatch s)
        fiberEquiv10 = FieldsGlue10.fieldsPathPGluing
      totalEquiv10 = Step11.Glued.total fiberEquiv10
      cochainView11 = V.cochainViewIso11 {X = X}

      unpackPullback11 : Iso (Pullback (res11 ol {X = X}) (res11 or {X = X}))
        (Pullback Total10.totalBottomLeft Total10.totalBottomRight)
      Iso.fun unpackPullback11 (l , r , p) =
        Iso.fun (cochainView11 L) l , Iso.fun (cochainView11 R) r , cong (Iso.fun (cochainView11 O)) p
      Iso.inv unpackPullback11 (l , r , p) =
        Iso.inv (cochainView11 L) l , Iso.inv (cochainView11 R) r , cong (Iso.inv (cochainView11 O)) p
      Iso.sec unpackPullback11 _ = refl
      Iso.ret unpackPullback11 _ = refl

      cochainSquare11 : (s : Cochain11 U X)
        → res11 ol {X = X} (res11 lu {X = X} s) ≡ res11 or {X = X} (res11 ru {X = X} s)
      cochainSquare11 s i = res11 (compositePath i) {X = X} s

      abstract
        cochainPullback11 : IsPullback {lb = res11 ol {X = X}} {rb = res11 or {X = X}}
          (res11 lu {X = X}) (res11 ru {X = X}) cochainSquare11
        cochainPullback11 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res11 ol {X = X}} {rb = res11 or {X = X}}
            (res11 lu {X = X}) (res11 ru {X = X}) cochainSquare11)
          (isoToEquiv unpackPullback11) (snd (compEquiv (isoToEquiv (cochainView11 U)) totalEquiv10))

      private module At11 = Layer 11 Cochain11 res11 const11 using (Fields; module Glue)
      open At11 public using () renaming (Fields to Fields11; module Glue to FieldsGlue11)

      private
        module Step12 = Layer.Extend 11 Cochain11 res11 const11 cochainSquare11 cochainPullback11
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step12 public using () renaming
        (left to fieldLeft11; right to fieldRight11
        ; bottomLeft to fieldBottomLeft11; bottomRight to fieldBottomRight11
        ; fieldSquare to fieldSquare11; module Total to Total11)

      abstract
        fiberEquiv11 : (s : Cochain11 U X) → isEquiv (Total11.fiberMatch s)
        fiberEquiv11 = FieldsGlue11.fieldsPathPGluing
      totalEquiv11 = Step12.Glued.total fiberEquiv11
      cochainView12 = V.cochainViewIso12 {X = X}

      unpackPullback12 : Iso (Pullback (res12 ol {X = X}) (res12 or {X = X}))
        (Pullback Total11.totalBottomLeft Total11.totalBottomRight)
      Iso.fun unpackPullback12 (l , r , p) =
        Iso.fun (cochainView12 L) l , Iso.fun (cochainView12 R) r , cong (Iso.fun (cochainView12 O)) p
      Iso.inv unpackPullback12 (l , r , p) =
        Iso.inv (cochainView12 L) l , Iso.inv (cochainView12 R) r , cong (Iso.inv (cochainView12 O)) p
      Iso.sec unpackPullback12 _ = refl
      Iso.ret unpackPullback12 _ = refl

      cochainSquare12 : (s : Cochain12 U X)
        → res12 ol {X = X} (res12 lu {X = X} s) ≡ res12 or {X = X} (res12 ru {X = X} s)
      cochainSquare12 s i = res12 (compositePath i) {X = X} s

      abstract
        cochainPullback12 : IsPullback {lb = res12 ol {X = X}} {rb = res12 or {X = X}}
          (res12 lu {X = X}) (res12 ru {X = X}) cochainSquare12
        cochainPullback12 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res12 ol {X = X}} {rb = res12 or {X = X}}
            (res12 lu {X = X}) (res12 ru {X = X}) cochainSquare12)
          (isoToEquiv unpackPullback12) (snd (compEquiv (isoToEquiv (cochainView12 U)) totalEquiv11))

      private module At12 = Layer 12 Cochain12 res12 const12 using (Fields; module Glue)
      open At12 public using () renaming (Fields to Fields12; module Glue to FieldsGlue12)

      private
        module Step13 = Layer.Extend 12 Cochain12 res12 const12 cochainSquare12 cochainPullback12
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step13 public using () renaming
        (left to fieldLeft12; right to fieldRight12
        ; bottomLeft to fieldBottomLeft12; bottomRight to fieldBottomRight12
        ; fieldSquare to fieldSquare12; module Total to Total12)

      abstract
        fiberEquiv12 : (s : Cochain12 U X) → isEquiv (Total12.fiberMatch s)
        fiberEquiv12 = FieldsGlue12.fieldsPathPGluing
      totalEquiv12 = Step13.Glued.total fiberEquiv12
      cochainView13 = V.cochainViewIso13 {X = X}

      unpackPullback13 : Iso (Pullback (res13 ol {X = X}) (res13 or {X = X}))
        (Pullback Total12.totalBottomLeft Total12.totalBottomRight)
      Iso.fun unpackPullback13 (l , r , p) =
        Iso.fun (cochainView13 L) l , Iso.fun (cochainView13 R) r , cong (Iso.fun (cochainView13 O)) p
      Iso.inv unpackPullback13 (l , r , p) =
        Iso.inv (cochainView13 L) l , Iso.inv (cochainView13 R) r , cong (Iso.inv (cochainView13 O)) p
      Iso.sec unpackPullback13 _ = refl
      Iso.ret unpackPullback13 _ = refl

      cochainSquare13 : (s : Cochain13 U X)
        → res13 ol {X = X} (res13 lu {X = X} s) ≡ res13 or {X = X} (res13 ru {X = X} s)
      cochainSquare13 s i = res13 (compositePath i) {X = X} s

      abstract
        cochainPullback13 : IsPullback {lb = res13 ol {X = X}} {rb = res13 or {X = X}}
          (res13 lu {X = X}) (res13 ru {X = X}) cochainSquare13
        cochainPullback13 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res13 ol {X = X}} {rb = res13 or {X = X}}
            (res13 lu {X = X}) (res13 ru {X = X}) cochainSquare13)
          (isoToEquiv unpackPullback13) (snd (compEquiv (isoToEquiv (cochainView13 U)) totalEquiv12))

      private module At13 = Layer 13 Cochain13 res13 const13 using (Fields; module Glue)
      open At13 public using () renaming (Fields to Fields13; module Glue to FieldsGlue13)

      private
        module Step14 = Layer.Extend 13 Cochain13 res13 const13 cochainSquare13 cochainPullback13
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step14 public using () renaming
        (left to fieldLeft13; right to fieldRight13
        ; bottomLeft to fieldBottomLeft13; bottomRight to fieldBottomRight13
        ; fieldSquare to fieldSquare13; module Total to Total13)

      abstract
        fiberEquiv13 : (s : Cochain13 U X) → isEquiv (Total13.fiberMatch s)
        fiberEquiv13 = FieldsGlue13.fieldsPathPGluing
      totalEquiv13 = Step14.Glued.total fiberEquiv13
      cochainView14 = V.cochainViewIso14 {X = X}

      unpackPullback14 : Iso (Pullback (res14 ol {X = X}) (res14 or {X = X}))
        (Pullback Total13.totalBottomLeft Total13.totalBottomRight)
      Iso.fun unpackPullback14 (l , r , p) =
        Iso.fun (cochainView14 L) l , Iso.fun (cochainView14 R) r , cong (Iso.fun (cochainView14 O)) p
      Iso.inv unpackPullback14 (l , r , p) =
        Iso.inv (cochainView14 L) l , Iso.inv (cochainView14 R) r , cong (Iso.inv (cochainView14 O)) p
      Iso.sec unpackPullback14 _ = refl
      Iso.ret unpackPullback14 _ = refl

      cochainSquare14 : (s : Cochain14 U X)
        → res14 ol {X = X} (res14 lu {X = X} s) ≡ res14 or {X = X} (res14 ru {X = X} s)
      cochainSquare14 s i = res14 (compositePath i) {X = X} s

      abstract
        cochainPullback14 : IsPullback {lb = res14 ol {X = X}} {rb = res14 or {X = X}}
          (res14 lu {X = X}) (res14 ru {X = X}) cochainSquare14
        cochainPullback14 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res14 ol {X = X}} {rb = res14 or {X = X}}
            (res14 lu {X = X}) (res14 ru {X = X}) cochainSquare14)
          (isoToEquiv unpackPullback14) (snd (compEquiv (isoToEquiv (cochainView14 U)) totalEquiv13))

      private module At14 = Layer 14 Cochain14 res14 const14 using (Fields; module Glue)
      open At14 public using () renaming (Fields to Fields14; module Glue to FieldsGlue14)

      private
        module Step15 = Layer.Extend 14 Cochain14 res14 const14 cochainSquare14 cochainPullback14
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step15 public using () renaming
        (left to fieldLeft14; right to fieldRight14
        ; bottomLeft to fieldBottomLeft14; bottomRight to fieldBottomRight14
        ; fieldSquare to fieldSquare14; module Total to Total14)

      abstract
        fiberEquiv14 : (s : Cochain14 U X) → isEquiv (Total14.fiberMatch s)
        fiberEquiv14 = FieldsGlue14.fieldsPathPGluing
      totalEquiv14 = Step15.Glued.total fiberEquiv14
      cochainView15 = V.cochainViewIso15 {X = X}

      unpackPullback15 : Iso (Pullback (res15 ol {X = X}) (res15 or {X = X}))
        (Pullback Total14.totalBottomLeft Total14.totalBottomRight)
      Iso.fun unpackPullback15 (l , r , p) =
        Iso.fun (cochainView15 L) l , Iso.fun (cochainView15 R) r , cong (Iso.fun (cochainView15 O)) p
      Iso.inv unpackPullback15 (l , r , p) =
        Iso.inv (cochainView15 L) l , Iso.inv (cochainView15 R) r , cong (Iso.inv (cochainView15 O)) p
      Iso.sec unpackPullback15 _ = refl
      Iso.ret unpackPullback15 _ = refl

      cochainSquare15 : (s : Cochain15 U X)
        → res15 ol {X = X} (res15 lu {X = X} s) ≡ res15 or {X = X} (res15 ru {X = X} s)
      cochainSquare15 s i = res15 (compositePath i) {X = X} s

      abstract
        cochainPullback15 : IsPullback {lb = res15 ol {X = X}} {rb = res15 or {X = X}}
          (res15 lu {X = X}) (res15 ru {X = X}) cochainSquare15
        cochainPullback15 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res15 ol {X = X}} {rb = res15 or {X = X}}
            (res15 lu {X = X}) (res15 ru {X = X}) cochainSquare15)
          (isoToEquiv unpackPullback15) (snd (compEquiv (isoToEquiv (cochainView15 U)) totalEquiv14))

      private module At15 = Layer 15 Cochain15 res15 const15 using (Fields; module Glue)
      open At15 public using () renaming (Fields to Fields15; module Glue to FieldsGlue15)

      private
        module Step16 = Layer.Extend 15 Cochain15 res15 const15 cochainSquare15 cochainPullback15
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step16 public using () renaming
        (left to fieldLeft15; right to fieldRight15
        ; bottomLeft to fieldBottomLeft15; bottomRight to fieldBottomRight15
        ; fieldSquare to fieldSquare15; module Total to Total15)

      abstract
        fiberEquiv15 : (s : Cochain15 U X) → isEquiv (Total15.fiberMatch s)
        fiberEquiv15 = FieldsGlue15.fieldsPathPGluing
      totalEquiv15 = Step16.Glued.total fiberEquiv15
      cochainView16 = V.cochainViewIso16 {X = X}

      unpackPullback16 : Iso (Pullback (res16 ol {X = X}) (res16 or {X = X}))
        (Pullback Total15.totalBottomLeft Total15.totalBottomRight)
      Iso.fun unpackPullback16 (l , r , p) =
        Iso.fun (cochainView16 L) l , Iso.fun (cochainView16 R) r , cong (Iso.fun (cochainView16 O)) p
      Iso.inv unpackPullback16 (l , r , p) =
        Iso.inv (cochainView16 L) l , Iso.inv (cochainView16 R) r , cong (Iso.inv (cochainView16 O)) p
      Iso.sec unpackPullback16 _ = refl
      Iso.ret unpackPullback16 _ = refl

      cochainSquare16 : (s : Cochain16 U X)
        → res16 ol {X = X} (res16 lu {X = X} s) ≡ res16 or {X = X} (res16 ru {X = X} s)
      cochainSquare16 s i = res16 (compositePath i) {X = X} s

      abstract
        cochainPullback16 : IsPullback {lb = res16 ol {X = X}} {rb = res16 or {X = X}}
          (res16 lu {X = X}) (res16 ru {X = X}) cochainSquare16
        cochainPullback16 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res16 ol {X = X}} {rb = res16 or {X = X}}
            (res16 lu {X = X}) (res16 ru {X = X}) cochainSquare16)
          (isoToEquiv unpackPullback16) (snd (compEquiv (isoToEquiv (cochainView16 U)) totalEquiv15))

      private module At16 = Layer 16 Cochain16 res16 const16 using (Fields; module Glue)
      open At16 public using () renaming (Fields to Fields16; module Glue to FieldsGlue16)

      private
        module Step17 = Layer.Extend 16 Cochain16 res16 const16 cochainSquare16 cochainPullback16
          (λ j s t p r u → t p r (mapCertificate j u))
          (λ s t i p r u → t p r (CC.certificateCommute p u i))
      open Step17 public using () renaming
        (left to fieldLeft16; right to fieldRight16
        ; bottomLeft to fieldBottomLeft16; bottomRight to fieldBottomRight16
        ; fieldSquare to fieldSquare16; module Total to Total16)

      abstract
        fiberEquiv16 : (s : Cochain16 U X) → isEquiv (Total16.fiberMatch s)
        fiberEquiv16 = FieldsGlue16.fieldsPathPGluing
      totalEquiv16 = Step17.Glued.total fiberEquiv16
      cochainView17 = V.cochainViewIso17 {X = X}

      unpackPullback17 : Iso (Pullback (res17 ol {X = X}) (res17 or {X = X}))
        (Pullback Total16.totalBottomLeft Total16.totalBottomRight)
      Iso.fun unpackPullback17 (l , r , p) =
        Iso.fun (cochainView17 L) l , Iso.fun (cochainView17 R) r , cong (Iso.fun (cochainView17 O)) p
      Iso.inv unpackPullback17 (l , r , p) =
        Iso.inv (cochainView17 L) l , Iso.inv (cochainView17 R) r , cong (Iso.inv (cochainView17 O)) p
      Iso.sec unpackPullback17 _ = refl
      Iso.ret unpackPullback17 _ = refl

      cochainSquare17 : (s : Cochain17 U X)
        → res17 ol {X = X} (res17 lu {X = X} s) ≡ res17 or {X = X} (res17 ru {X = X} s)
      cochainSquare17 s i = res17 (compositePath i) {X = X} s

      abstract
        cochainPullback17 : IsPullback {lb = res17 ol {X = X}} {rb = res17 or {X = X}}
          (res17 lu {X = X}) (res17 ru {X = X}) cochainSquare17
        cochainPullback17 = isEquiv[equivFunA≃B∘f]→isEquiv[f]
          (pullbackMap {lb = res17 ol {X = X}} {rb = res17 or {X = X}}
            (res17 lu {X = X}) (res17 ru {X = X}) cochainSquare17)
          (isoToEquiv unpackPullback17) (snd (compEquiv (isoToEquiv (cochainView17 U)) totalEquiv16))
